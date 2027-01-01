module

public import SymPlGH.Problem.CaiChen.CaiChenRuntimePacketGrammarPenultimate
public import SymPlGH.Problem.CaiChen.CaiChenBasePacketTotalInput
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveFixedReset
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorRow

/-!
# Final source-paid packet stack from a runtime grammar

The packet grammar constructs the final useful stack at depth one
below the number of CSP variables. Its printed stack is certified
as source paid with no packet bytes supplied by the evaluator's
runtime input.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

/-- The final useful packet level is one less than the public
variable count. -/
noncomputable def finalPacketLevelProgram
    {d : ℕ} {K : Type*} [Field K]
    (L : WeightedLanguage K d) :
    Program (CheckedRawCSP L) ℕ
      (checkedRawCSPBitEncoding L) natBitEncoding := by
  let C := checkedRawCSPBitEncoding L
  let R := RawInstance.complexityBitEncoding
  let raw : Program (CheckedRawCSP L) RawInstance C R :=
    Program.eraseSubtype R
      (fun code => code.WellFormed L.toIndexedArityFamily)
  let count : Program (CheckedRawCSP L) ℕ C
      natBitEncoding :=
    (lengthFramedList unitBitEncoding).comp
      (RawInstance.variableMarkersProgram.comp raw)
  let predecessor : Program ℕ ℕ natBitEncoding
      natBitEncoding :=
    subtractSucc.comp
      ((Program.identity natBitEncoding).fanout
        (constant natBitEncoding natBitEncoding 0))
  exact predecessor.comp count

/-- The final packet level is the number of variables minus one. -/
@[simp] theorem finalPacketLevelProgram_run
    {d : ℕ} {K : Type*} [Field K]
    (L : WeightedLanguage K d)
    (input : CheckedRawCSP L) :
    (finalPacketLevelProgram L).run input =
      input.val.variableCount - 1 := by
  simp [finalPacketLevelProgram]
  change (List.replicate input.val.variableCount ()).length - 1 = _
  simp

/-- Fixed cap coefficients for the public packet-stack program. -/
noncomputable def finalPacketCapConstant
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) : ℕ :=
  Classical.choose (selfGeneratingPacketStackStateBudget_poly P L)

/-- The exponent of the final packet stack cap. -/
noncomputable def finalPacketCapExponent
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) : ℕ :=
  Classical.choose (Classical.choose_spec
    (selfGeneratingPacketStackStateBudget_poly P L))

/-- The final packet cap is a majorant. -/
theorem finalPacketCap_majorant
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (sourceBits : ℕ) :
    selfGeneratingPacketStackStateBudget P L sourceBits ≤
      finalPacketCapConstant P L *
        (sourceBits + 1) ^ finalPacketCapExponent P L := by
  exact (Classical.choose_spec (Classical.choose_spec
    (selfGeneratingPacketStackStateBudget_poly P L))) sourceBits

/-- A fixed runtime grammar prints the last useful packet stack
from a checked CSP with at least two variables. -/
noncomputable def conditionalFinalPacketStackProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (grammar : RuntimeIndexedPacketGrammar P L fallback
      operation)
    (reset : CheckedRawCSP L × OriginalMarginalPacketStack P L) :
    Program (BasePacketInput L)
      (OriginalMarginalPacketStack P L)
      (basePacketInputEncoding L)
      (originalMarginalPacketStackEncoding P L) := by
  let C := checkedRawCSPBitEncoding L
  let In := basePacketInputEncoding L
  let N := natBitEncoding
  let raw : Program (BasePacketInput L) (CheckedRawCSP L)
      In C :=
    Program.eraseSubtype C (IsBasePacketInput L)
  let level : Program (BasePacketInput L) ℕ In N :=
    (finalPacketLevelProgram L).comp raw
  exact (selfGeneratingPacketStackSourceProgram P L
    grammar.nextProgram reset
    (finalPacketCapConstant P L)
    (finalPacketCapExponent P L)).comp (raw.fanout level)

/-- The conditional final stack program computes the self-generating packet stack. -/
@[simp] theorem conditionalFinalPacketStackProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (grammar : RuntimeIndexedPacketGrammar P L fallback
      operation)
    (reset : CheckedRawCSP L × OriginalMarginalPacketStack P L)
    (input : BasePacketInput L) :
    (conditionalFinalPacketStackProgram P L fallback
      operation grammar reset).run input =
      (selfGeneratingPacketStackSourceProgram P L
        grammar.nextProgram reset
        (finalPacketCapConstant P L)
        (finalPacketCapExponent P L)).run
          (input.val, input.val.val.variableCount - 1) := by
  simp [conditionalFinalPacketStackProgram]

/-- The final stack is source paid and has length exactly one less
than the checked CSP variable count. -/
theorem conditionalFinalPacketStackProgram_sourcePaid
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (grammar : RuntimeIndexedPacketGrammar P L fallback
      operation)
    (reset : CheckedRawCSP L × OriginalMarginalPacketStack P L)
    (input : BasePacketInput L) :
    IsSourcePaidOriginalMarginalPacketStack P L fallback
      operation input.val
      ((conditionalFinalPacketStackProgram P L fallback
        operation grammar reset).run input) ∧
    ((conditionalFinalPacketStackProgram P L fallback
      operation grammar reset).run input).length + 1 =
        input.val.val.variableCount := by
  have hroom : input.val.val.variableCount - 1 + 1 ≤
      input.val.val.variableCount := by
    have h := input.property
    dsimp [IsBasePacketInput] at h
    omega
  have h := selfGeneratingPacketStackSourceProgram_sourcePaid_penultimate
    P L fallback operation grammar.nextProgram reset
    (fun input stack hpaid hroom =>
      grammar.next_sourcePaid input stack hpaid hroom)
    (finalPacketCapConstant P L)
    (finalPacketCapExponent P L)
    (finalPacketCap_majorant P L)
    input.val (input.val.val.variableCount - 1) hroom
  rw [conditionalFinalPacketStackProgram_run]
  exact ⟨h.1, by omega⟩

/-- The final source has only the checked CSP and printed stack as
its physical encoding. -/
noncomputable def conditionalFinalPacketSourceProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (grammar : RuntimeIndexedPacketGrammar P L fallback
      operation)
    (reset : CheckedRawCSP L × OriginalMarginalPacketStack P L) :
    Program (BasePacketInput L)
      (SourcePaidPacketStackSource P L fallback operation)
      (basePacketInputEncoding L)
      (sourcePaidPacketStackSourceEncoding P L fallback
        operation) := by
  let C := checkedRawCSPBitEncoding L
  let In := basePacketInputEncoding L
  let Stack := originalMarginalPacketStackEncoding P L
  let raw : Program (BasePacketInput L) (CheckedRawCSP L)
      In C := Program.eraseSubtype C (IsBasePacketInput L)
  let stack : Program (BasePacketInput L)
      (OriginalMarginalPacketStack P L) In Stack :=
    conditionalFinalPacketStackProgram P L fallback operation
      grammar reset
  apply (raw.fanout stack).certifyOutput
  intro input
  exact (conditionalFinalPacketStackProgram_sourcePaid P L
    fallback operation grammar reset input).1

/-- The conditional final packet source program pairs the input with the output of the conditional
    final packet stack program. -/
@[simp] theorem conditionalFinalPacketSourceProgram_run_val
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (grammar : RuntimeIndexedPacketGrammar P L fallback
      operation)
    (reset : CheckedRawCSP L × OriginalMarginalPacketStack P L)
    (input : BasePacketInput L) :
    ((conditionalFinalPacketSourceProgram P L fallback
      operation grammar reset).run input).val =
      (input.val,
        (conditionalFinalPacketStackProgram P L fallback
          operation grammar reset).run input) := by
  rfl

end SymPlGH.Problem.CaiChen
