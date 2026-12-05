module

public import Kraken.X64.Parser.Source
public meta import Kraken.X64.Parser.Source
import Kraken.X64.Parser

open Lean Elab Term Kraken.X64.Parser

private meta def functionSource (body : String) : String :=
  ".section .text.f,\"ax\",@progbits\n.global f\n.type f,@function\nf:\n" ++
  body ++ "\n.size f,.-f\n"

private meta def dataSource (body : String) : String :=
  ".section .table, \"aw\", @progbits\n.balign 8\n" ++ body

private meta def parseFunction (source : String) : TermElabM Expr :=
  elabSourceSection "f.S" source ".text.f" (.function "f")

private meta def parseData (source : String) : TermElabM Expr :=
  elabSourceSection "table.S" source ".table" (.writableData 8 ["slot"])

local elab "testFunction " body:str : term => parseFunction (functionSource body.getString)
local elab "testData " body:str : term => parseData (dataSource body.getString)

-- Whitespace in metadata, local labels and assembler comments preserve the instruction stream.
example : (testFunction ".Lloop:\n hlt # stop\n jmp .Lloop") =
    ⸨prog| f:
           .Lloop:
           hlt
           jmp .Lloop ⸩ := rfl

-- Keep each qword and place the exported symbol between the two lists of words.
example : (testData ".quad 1, 0xff\n.global slot\nslot:\n.quad 0, 18446744073709551615") =
    ⸨prog| .quad 1
           .quad 255
           slot:
           .quad 0
           .quad 0xffffffffffffffff ⸩ := rfl

private meta def expectError (act : TermElabM Expr) (message : String) : TermElabM Unit := do
  try
    discard act
  catch ex =>
    unless (← ex.toMessageData.toString).contains message do throw ex
    return
  throwError "expected import to fail with '{message}'"

-- Fail at the original file and line for unsupported constructs, including assembly that
-- the inline Lean grammar deliberately accepts.
run_cmd Command.liftTermElabM do
  for line in [".p2align 4", ".quad 1", ".include \"other.S\"", "unknown_op %rax",
      "hlt -- comment", "hlt /- comment -/", "❰someDirective❱", "movq $010, %rax", "ret; hlt"] do
    expectError (parseFunction (functionSource line)) s!"f.S:5: {line}:"

run_cmd Command.liftTermElabM do
  let source := functionSource "ret"
  for (before, after) in [(".text.f", ".other"), (".global f", ".global g"),
      ("@function", "@object"), ("f:", "g:"), (".-f", ".-g")] do
    expectError (parseFunction (source.replace before after)) "expected"
  expectError (parseFunction (source ++ ".byte 0")) "expected '.size"

run_cmd Command.liftTermElabM do
  let header := ".global slot\nslot:\n"
  for line in [".balign 16", ".section .other", ".zero 8", ".quad 1,", ".quad 010",
      ".quad symbol", ".quad 0x10000000000000000", "slot:", "hlt"] do
    expectError (parseData (dataSource (header ++ line))) s!"table.S:5: {line}:"
  expectError (parseData ((dataSource header).replace ".balign 8" ".balign 4")) "expected '.balign 8'"
  expectError (parseData (dataSource ".global slot\nother:")) "expected defined global symbols"
  expectError (parseData (dataSource "slot:")) "expected defined global symbols"
