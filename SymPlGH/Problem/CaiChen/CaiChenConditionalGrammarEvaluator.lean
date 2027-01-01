module

public import SymPlGH.Problem.CaiChen.CaiChenConditionalFinalValue
public import SymPlGH.Problem.CaiChen.CaiChenSmallVariableTerminalDispatch

/-!
# Fixed-language evaluator from a runtime packet grammar

The grammar supplies the source-paid packet append. A fixed program
dispatches zero- and one-variable inputs to their direct evaluators;
all other inputs use the final packet stack and its exact marginal
row. The checked CSP is the only runtime input.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

/-- A single standard-TM2 program computing the original weighted
CSP partition function when a uniform packet grammar is supplied. -/
noncomputable def conditionalGrammarPartitionProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (grammar : RuntimeIndexedPacketGrammar P L fallback
      operation)
    (reset : CheckedRawCSP L × OriginalMarginalPacketStack P L) :
    Program (CheckedRawCSP L) P.K
      (checkedRawCSPBitEncoding L) P.bitEncoding := by
  let C := checkedRawCSPBitEncoding L
  let R := RawInstance.complexityBitEncoding
  let raw : Program (CheckedRawCSP L) RawInstance C R :=
    Program.eraseSubtype R
      (fun code => code.WellFormed L.toIndexedArityFamily)
  let count : Program (CheckedRawCSP L) ℕ C
      natBitEncoding :=
    (lengthFramedList unitBitEncoding).comp
      (RawInstance.variableMarkersProgram.comp raw)
  let atLeastTwo : Program (CheckedRawCSP L) Bool C
      boolBitEncoding :=
    lessThan.comp
      ((constant C natBitEncoding 1).fanout count)
  let positive : Program (CheckedRawCSP L) P.K C
      P.bitEncoding :=
    (conditionalPositivePartitionProgram P L fallback
      operation grammar reset).comp
        (basePacketInputTotalizerProgram L)
  let small := smallVariablePartitionProgram P L fallback
  exact (selectByBool P.bitEncoding).comp
    (atLeastTwo.fanout (positive.fanout small))

/-- The conditional grammar program dispatches on the number of variables. -/
@[simp] theorem conditionalGrammarPartitionProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (grammar : RuntimeIndexedPacketGrammar P L fallback
      operation)
    (reset : CheckedRawCSP L × OriginalMarginalPacketStack P L)
    (input : CheckedRawCSP L) :
    (conditionalGrammarPartitionProgram P L fallback operation
      grammar reset).run input =
      if 2 ≤ input.val.variableCount then
        (conditionalPositivePartitionProgram P L fallback
          operation grammar reset).run
            ((basePacketInputTotalizerProgram L).run input)
      else (smallVariablePartitionProgram P L fallback).run
        input := by
  simp [conditionalGrammarPartitionProgram]
  have hcondition :
      (1 < ((RawInstance.variableMarkersProgram.comp
        (Program.eraseSubtype
          RawInstance.complexityBitEncoding
          (fun code =>
            code.WellFormed L.toIndexedArityFamily))).run
              input).length) ↔
        (2 ≤ input.val.variableCount) := by
    change (1 < (List.replicate input.val.variableCount ()).length) ↔ _
    simp
    omega
  exact ite_congr
    (propext hcondition)
    (fun _ => rfl) (fun _ => rfl)

end SymPlGH.Problem.CaiChen
