module

public import SymPlGH.Problem.CaiChen.CaiChenRecursiveNextRecordBitCap
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# Costed append and byte invariant for recursive packet records

One completed child record is printed and appended to a framed list.
The list-size theorem needs a depth allowance and the same explicit
byte cap for every older record and the newly printed record.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Append one record printed by a supplied standard-TM2 program. -/
noncomputable def appendPrintedPacketRecordProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    {Input : Type} (inputEncoding : BitEncoding Input)
    (printer : Program Input (OriginalMarginalPacketRecord P L)
      inputEncoding (originalMarginalPacketRecordEncoding P L)) :
    Program (OriginalMarginalPacketStack P L × Input)
      (OriginalMarginalPacketStack P L)
      (prodBitEncoding
        (originalMarginalPacketStackEncoding P L)
        inputEncoding)
      (originalMarginalPacketStackEncoding P L) := by
  let R := originalMarginalPacketRecordEncoding P L
  let Stack := originalMarginalPacketStackEncoding P L
  let In := prodBitEncoding Stack inputEncoding
  let stack : Program _ _ In Stack :=
    projectFirst Stack inputEncoding
  let input : Program _ _ In inputEncoding :=
    projectSecond Stack inputEncoding
  let one := (singletonFramedList R).comp
    (printer.comp input)
  exact (appendFramedList R).comp (stack.fanout one)

/-- The append program adds the printed packet record to the stack. -/
@[simp] theorem appendPrintedPacketRecordProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    {Input : Type} (inputEncoding : BitEncoding Input)
    (printer : Program Input (OriginalMarginalPacketRecord P L)
      inputEncoding (originalMarginalPacketRecordEncoding P L))
    (stack : OriginalMarginalPacketStack P L)
    (input : Input) :
    (appendPrintedPacketRecordProgram P L inputEncoding
      printer).run (stack, input) =
        stack ++ [printer.run input] := by
  rfl

end SymPlGH.Problem.CaiChen
