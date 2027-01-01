module

public import SymPlGH.Problem.CaiChen.CaiChenCertifiedRuntimePacketFinal
public import SymPlGH.Problem.CaiChen.CaiChenConditionalGrammarEvaluator

/-!
# Evaluator from a certified runtime packet grammar

The certified grammar prints the same source-paid final packet source
used by the fixed successor-row evaluator. Its extra semantic frame
proofs control intermediate recursive steps and carry no runtime bits.
The final scalar program receives only the checked CSP.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP
open scoped BigOperators

/-- On the positive packet branch, sum the exact final successor
row printed from the certified grammar's source-paid projection. -/
noncomputable def certifiedPositivePartitionProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (grammar : CertifiedRuntimePacketGrammar P L fallback
      operation defaultRecord)
    (reset : CheckedRawCSP L × OriginalMarginalPacketStack P L) :
    Program (BasePacketInput L) P.K
      (basePacketInputEncoding L) P.bitEncoding := by
  let In := basePacketInputEncoding L
  let Source := sourcePaidPacketStackSourceEncoding P L fallback
    operation
  let Prefix := listBitEncoding (finBitEncoding d)
  let source : Program (BasePacketInput L)
      (SourcePaidPacketStackSource P L fallback operation)
      In Source := grammar.finalSourceProgram reset
  let empty : Program (BasePacketInput L) (List (Fin d))
      In Prefix := constant In Prefix []
  let row := (sourcePaidSuccessorRowProgram P L fallback
    operation
    (sourcePaidAdaptiveFixedRowCapConstant P L fallback
      operation)
    (sourcePaidAdaptiveFixedRowCapExponent P L fallback
      operation)).comp (source.fanout empty)
  exact P.fieldListSum.comp row

/-- The certified positive partition program sums the successor rows of the final packet source
    produced by the certified grammar. -/
@[simp] theorem certifiedPositivePartitionProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (grammar : CertifiedRuntimePacketGrammar P L fallback
      operation defaultRecord)
    (reset : CheckedRawCSP L × OriginalMarginalPacketStack P L)
    (input : BasePacketInput L) :
    (certifiedPositivePartitionProgram P L fallback operation
      defaultRecord grammar reset).run input =
      ((sourcePaidSuccessorRowProgram P L fallback operation
        (sourcePaidAdaptiveFixedRowCapConstant P L fallback
          operation)
        (sourcePaidAdaptiveFixedRowCapExponent P L fallback
          operation)).run
        ((grammar.finalSourceProgram reset).run input, [])).sum := by
  rfl

/-- The complete fixed-language evaluator dispatches zero- and
one-variable inputs directly and uses the certified packet grammar
for every larger checked CSP. -/
noncomputable def certifiedGrammarPartitionProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (grammar : CertifiedRuntimePacketGrammar P L fallback
      operation defaultRecord)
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
    (certifiedPositivePartitionProgram P L fallback operation
      defaultRecord grammar reset).comp
        (basePacketInputTotalizerProgram L)
  let small := smallVariablePartitionProgram P L fallback
  exact (selectByBool P.bitEncoding).comp
    (atLeastTwo.fanout (positive.fanout small))

/-- The grammar partition program dispatches on the number of variables. -/
@[simp] theorem certifiedGrammarPartitionProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (grammar : CertifiedRuntimePacketGrammar P L fallback
      operation defaultRecord)
    (reset : CheckedRawCSP L × OriginalMarginalPacketStack P L)
    (input : CheckedRawCSP L) :
    (certifiedGrammarPartitionProgram P L fallback operation
      defaultRecord grammar reset).run input =
      if 2 ≤ input.val.variableCount then
        (certifiedPositivePartitionProgram P L fallback operation
          defaultRecord grammar reset).run
            ((basePacketInputTotalizerProgram L).run input)
      else (smallVariablePartitionProgram P L fallback).run
        input := by
  simp [certifiedGrammarPartitionProgram]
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
  exact ite_congr (propext hcondition)
    (fun _ => rfl) (fun _ => rfl)

end SymPlGH.Problem.CaiChen
