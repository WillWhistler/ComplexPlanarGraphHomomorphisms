module

public import SymPlGH.Problem.CaiChen.CaiChenTypedRuntimePacketFold
public import SymPlGH.Problem.CaiChen.CaiChenCertifiedRuntimeGrammarEvaluator

/-!
# Checked CSP evaluator from a typed certified packet grammar

The runtime input is only the checked CSP. A proof-erased certified
fold builds the final packet stack; the source-paid row
machine evaluates the last marginal row.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP
open scoped BigOperators

/-- Final certified stack source for a checked CSP with at least
two variables. -/
noncomputable def TypedRuntimePacketGrammar.finalSourceProgram
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (grammar : TypedRuntimePacketGrammar P L fallback operation
      defaultRecord) :
    Program (BasePacketInput L)
      (SourcePaidPacketStackSource P L fallback operation)
      (basePacketInputEncoding L)
      (sourcePaidPacketStackSourceEncoding P L fallback
        operation) := by
  let In := basePacketInputEncoding L
  let C := checkedRawCSPBitEncoding L
  let Stack := originalMarginalPacketStackEncoding P L
  let Pair := prodBitEncoding C Stack
  let State := certifiedRuntimePacketStateEncoding P L fallback
    operation defaultRecord
  let raw : Program (BasePacketInput L) (CheckedRawCSP L)
      In C := Program.eraseSubtype C (IsBasePacketInput L)
  let level : Program (BasePacketInput L) ℕ In natBitEncoding :=
    (finalPacketLevelProgram L).comp raw
  let state := grammar.sourceProgram.comp (raw.fanout level)
  let pair : Program (BasePacketInput L)
      (CheckedRawCSP L × OriginalMarginalPacketStack P L)
      In Pair :=
    (Program.eraseSubtype Pair
      (fun pair : CheckedRawCSP L ×
        OriginalMarginalPacketStack P L =>
        IsCertifiedSourcePaidPacketStack P L fallback operation
          defaultRecord pair.1 pair.2)).comp state
  exact pair.certifyOutput (by
    intro input
    exact (state.run input).property.sourcePaid)

/-- The final source is the grammar source at level `n - 1`, where `n` is the number of variables
    of the input. -/
@[simp] theorem TypedRuntimePacketGrammar.finalSourceProgram_val
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (grammar : TypedRuntimePacketGrammar P L fallback operation
      defaultRecord)
    (input : BasePacketInput L) :
    (grammar.finalSourceProgram.run input).val =
      (grammar.sourceProgram.run
        (input.val, input.val.val.variableCount - 1)).val := by
  change (grammar.sourceProgram.run
    (input.val, (finalPacketLevelProgram L).run input.val)).val = _
  rw [finalPacketLevelProgram_run]

/-- The final source retains the checked CSP and has exactly one
less packet than the number of variables. -/
theorem TypedRuntimePacketGrammar.finalSourceProgram_invariant
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (grammar : TypedRuntimePacketGrammar P L fallback operation
      defaultRecord)
    (input : BasePacketInput L) :
    (grammar.finalSourceProgram.run input).val.1 = input.val ∧
    (grammar.finalSourceProgram.run input).val.2.length + 1 =
      input.val.val.variableCount := by
  have hroom : input.val.val.variableCount - 1 + 1 ≤
      input.val.val.variableCount := by
    have h := input.property
    dsimp [IsBasePacketInput] at h
    omega
  have h := grammar.sourceProgram_invariant input.val
    (input.val.val.variableCount - 1) hroom
  rw [grammar.finalSourceProgram_val]
  exact ⟨h.1, by omega⟩

/-- Sum the final exact successor row. -/
noncomputable def TypedRuntimePacketGrammar.positiveProgram
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (grammar : TypedRuntimePacketGrammar P L fallback operation
      defaultRecord) :
    Program (BasePacketInput L) P.K
      (basePacketInputEncoding L) P.bitEncoding := by
  let In := basePacketInputEncoding L
  let Source := sourcePaidPacketStackSourceEncoding P L fallback
    operation
  let Prefix := listBitEncoding (finBitEncoding d)
  let source : Program (BasePacketInput L)
      (SourcePaidPacketStackSource P L fallback operation)
      In Source := grammar.finalSourceProgram
  let empty : Program (BasePacketInput L) (List (Fin d))
      In Prefix := constant In Prefix []
  let row := (sourcePaidSuccessorRowProgram P L fallback
    operation
    (sourcePaidAdaptiveFixedRowCapConstant P L fallback
      operation)
    (sourcePaidAdaptiveFixedRowCapExponent P L fallback
      operation)).comp (source.fanout empty)
  exact P.fieldListSum.comp row

/-- The positive program returns the sum of the successor row computed from the final source of the
    input. -/
@[simp] theorem TypedRuntimePacketGrammar.positiveProgram_run
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (grammar : TypedRuntimePacketGrammar P L fallback operation
      defaultRecord)
    (input : BasePacketInput L) :
    grammar.positiveProgram.run input =
      ((sourcePaidSuccessorRowProgram P L fallback operation
        (sourcePaidAdaptiveFixedRowCapConstant P L fallback
          operation)
        (sourcePaidAdaptiveFixedRowCapExponent P L fallback
          operation)).run
        (grammar.finalSourceProgram.run input, [])).sum := by
  rfl

/-- The positive program computes the partition function. -/
theorem TypedRuntimePacketGrammar.positiveProgram_exact
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (grammar : TypedRuntimePacketGrammar P L fallback operation
      defaultRecord)
    (input : BasePacketInput L) :
    grammar.positiveProgram.run input =
      checkedRawCSPPartition L input.val := by
  let source := grammar.finalSourceProgram.run input
  have hsource := grammar.finalSourceProgram_invariant input
  have hbase : source.val.1 = input.val := hsource.1
  have hlen : source.val.2.length + 1 =
      input.val.val.variableCount := hsource.2
  have hcount : ([] : List (Fin d)).length + 1 +
      source.val.2.length = source.val.1.val.variableCount := by
    simp only [List.length_nil, Nat.zero_add]
    rw [hbase]
    omega
  rw [grammar.positiveProgram_run]
  change ((sourcePaidSuccessorRowProgram P L fallback operation
    (sourcePaidAdaptiveFixedRowCapConstant P L fallback
      operation)
    (sourcePaidAdaptiveFixedRowCapExponent P L fallback
      operation)).run (source, [])).sum = _
  rw [sourcePaidAdaptiveFixedRowCaps_exact P L fallback
    operation source [] hcount]
  rw [List.sum_ofFn]
  simp only [List.nil_append]
  have hsum : (∑ colour : Fin d,
      suffixMarginal (rawListWeight L source.val.1)
        source.val.2.length [colour]) =
      suffixMarginal (rawListWeight L source.val.1)
        (source.val.2.length + 1) [] := by
    rfl
  rw [hsum, hbase, hlen, suffixMarginal_eq_assignmentSum]
  simp only [List.nil_append]
  simp_rw [rawListWeight_ofFn]
  rfl

/-- Total checked-CSP evaluator from the typed runtime grammar. -/
noncomputable def TypedRuntimePacketGrammar.partitionProgram
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (grammar : TypedRuntimePacketGrammar P L fallback operation
      defaultRecord) :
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
    grammar.positiveProgram.comp
      (basePacketInputTotalizerProgram L)
  let small := smallVariablePartitionProgram P L fallback
  exact (selectByBool P.bitEncoding).comp
    (atLeastTwo.fanout (positive.fanout small))

/-- The partition program dispatches on the number of variables. -/
@[simp] theorem TypedRuntimePacketGrammar.partitionProgram_run
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (grammar : TypedRuntimePacketGrammar P L fallback operation
      defaultRecord)
    (input : CheckedRawCSP L) :
    grammar.partitionProgram.run input =
      if 2 ≤ input.val.variableCount then
        grammar.positiveProgram.run
          ((basePacketInputTotalizerProgram L).run input)
      else (smallVariablePartitionProgram P L fallback).run
        input := by
  simp [TypedRuntimePacketGrammar.partitionProgram]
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

/-- The partition program of a typed packet grammar is exact. -/
theorem TypedRuntimePacketGrammar.partitionProgram_exact
    {d : ℕ} {P : Presentation d}
    {L : WeightedLanguage P.K d}
    {fallback : Fin d}
    {operation : Fin d → Fin d → Fin d → Fin d}
    {defaultRecord : OriginalMarginalPacketRecord P L}
    (grammar : TypedRuntimePacketGrammar P L fallback operation
      defaultRecord)
    (input : CheckedRawCSP L) :
    grammar.partitionProgram.run input =
      checkedRawCSPPartition L input := by
  rw [grammar.partitionProgram_run]
  by_cases hbig : 2 ≤ input.val.variableCount
  · simp only [hbig, ↓reduceIte]
    rw [grammar.positiveProgram_exact]
    exact congrArg (checkedRawCSPPartition L)
      (basePacketInputTotalizerProgram_of_two_le L input hbig)
  · simp only [hbig, ↓reduceIte]
    exact smallVariablePartitionProgram_exact P L fallback
      input (by omega)

end SymPlGH.Problem.CaiChen
