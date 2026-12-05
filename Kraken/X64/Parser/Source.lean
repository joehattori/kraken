module

public meta import Kraken.X64.Parser.Elab
public import Kraken.X64.Parser.Elab

namespace Kraken.X64.Parser

open Lean Elab Term Kraken.Parser

public meta section

/-- The supported single-section ELF source formats. A data section begins at its declared
alignment and contains literal qwords. Its global symbols must be defined in the section. -/
inductive SourceSection where
  | function (symbol : String)
  | writableData (alignment : Nat) (globals : List String)

private structure Line where
  number : Nat
  code : String

private def words (s : String) : List String :=
  (s.splitToList Char.isWhitespace).filter (!·.isEmpty)

private def symbol (s : String) : Bool := isAsmIdent s && s != "."

private def label? (code : String) : Option String := do
  guard (code.endsWith ":")
  let name := (code.dropEnd 1).toString.trimAscii.toString
  guard (symbol name)
  return name

private def sourceLines (source : String) : List Line :=
  (source.splitOn "\n").zipIdx 1 |>.filterMap fun (raw, n) => do
    let code := ((raw.splitOn "#").head!).trimAscii.toString
    guard (!code.isEmpty)
    return ⟨n, code⟩

private def metadataTokens (s : String) : List String :=
  words (((s.replace "," " , ").replace ":" " : ").replace "-" " - ")

private def expectLine (path : String) (lines : List Line) (expected : String) :
    TermElabM (List Line) := do
  let line :: rest := lines | throwError "{path}: expected '{expected}' at end of file"
  unless metadataTokens line.code == metadataTokens expected do
    throwError "{path}:{line.number}: expected '{expected}', found '{line.code}'"
  return rest

/-- GAS treats a leading zero as octal. Only accept number spellings that the embedded
parser and the assembler both read as decimal or hexadecimal. -/
private def sourceNumber (s : String) : Bool :=
  if s.startsWith "0x" then
    let digits := (s.drop 2).toString
    !digits.isEmpty && digits.toList.all (fun c => c.isDigit || ('a' ≤ c.toLower && c.toLower ≤ 'f'))
  else
    (s == "0" || !s.startsWith "0") && !s.isEmpty && s.toList.all Char.isDigit

private def instruction (code : String) : TermElabM Expr := do
  -- Keep Lean comments, escapes and term antiquotations out of an external assembly file.
  let wordChar := fun (c : Char) => c.isAlphanum || c == '_' || c == '.'
  unless code.toList.all (fun c => wordChar c || " \t%,()+-$*".toList.contains c) &&
      !code.contains "--" && !code.startsWith "." do
    throwError "unsupported instruction syntax"
  for token in code.splitToList (!wordChar ·) do
    if token == "." || (token.toList.head?.any Char.isDigit && !sourceNumber token) then
      throwError "unsupported assembly operand '{token}'"
  if (words code).head? == some "nop" && code != "nop" then
    throwError "the Kraken sized-nop shorthand is unsupported in source files"
  let ins ← elabCategory `x64_instr elabInstr code
  return mkApp3 (mkConst ``Kraken.Directive.instr) (mkConst ``Instr) (mkConst ``ConstExpr) ins

/-- Parse one complete, unpreprocessed x86-64 AT&T ELF section. Every non-comment line
must contribute a directive to the program or match the declared ELF metadata. Only a
leading data alignment is supported, so no internal padding can disappear during import. -/
def elabSourceSection (path source sectionName : String) (kind : SourceSection) : TermElabM Expr := do
  unless symbol sectionName do throwError "{path}: invalid section name '{sectionName}'"
  let flags := match kind with | .function _ => "ax" | .writableData .. => "aw"
  let lines ← expectLine path (sourceLines source) s!".section {sectionName}, \"{flags}\", @progbits"
  let body ← match kind with
    | .function name => do
      unless symbol name do throwError "{path}: invalid function symbol '{name}'"
      let lines ← expectLine path lines s!".global {name}"
      let lines ← expectLine path lines s!".type {name}, @function"
      let _ ← expectLine path lines s!"{name}:"
      let _ ← expectLine path lines.getLast?.toList s!".size {name}, . - {name}"
      pure lines.dropLast
    | .writableData alignment _ => do
      unless alignment.isPowerOfTwo do throwError "{path}: expected a power-of-two byte alignment"
      expectLine path lines s!".balign {alignment}"
  let mut directives := #[]
  let mut labels := #[]
  let mut exports := #[]
  for line in body do
    try
      if let some name := label? line.code then
        if labels.contains name then throwError "duplicate label '{name}'"
        labels := labels.push name
        directives := directives.push (toExpr (.label name : _root_.Directive))
      else
        match kind with
        | .function _ => directives := directives.push (← instruction line.code)
        | .writableData .. =>
          match words line.code with
          | [".global", name] =>
            unless symbol name do throwError "invalid global symbol '{name}'"
            exports := exports.push name
          | ".quad" :: _ =>
            for field in (line.code.drop 5).toString.splitOn "," do
              let value := field.trimAscii.toString
              unless sourceNumber value do throwError "expected a literal qword, found '{value}'"
              directives := directives.push (← elabCategory `x64_directive elabDirective (".quad " ++ value))
          | _ => throwError "unsupported data directive"
    catch ex =>
      throwError "{path}:{line.number}: {line.code}: {ex.toMessageData}"
  if let .writableData _ globals := kind then
    unless exports.all labels.contains && exports.toList.mergeSort == globals.mergeSort do
      throwError "{path}: expected defined global symbols {globals}, found {exports.toList}"
  Meta.mkListLit (mkConst ``_root_.Directive) directives.toList

private def includeSection (file : StrLit) (sectionName : StrLit) (kind : SourceSection) :
    TermElabM Expr := withRef file do
  let sourceFile : System.FilePath := ← getFileName
  let some dir := sourceFile.parent | throwError "cannot locate importing module '{sourceFile}'"
  let path := dir / file.getString
  elabSourceSection path.toString (← IO.FS.readFile path) sectionName.getString kind

/-- Import a global function from an executable ELF section. Paths are relative to the Lean file. -/
elab "include_x64_function " file:str " section " sec:str " function " name:str : term =>
  includeSection file sec (.function name.getString)

/-- Import a writable ELF section with its required leading byte alignment and exported labels. -/
elab "include_x64_data " file:str " section " sec:str " align " n:num " globals " "[" names:str,* "]" : term =>
  includeSection file sec (.writableData n.getNat (names.getElems.toList.map (·.getString)))

end

end Kraken.X64.Parser
