module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuComplementPinnedSourceValue
public import SymPlGH.Problem.Nonplanar.NonplanarOpenCSPHardness
public import SymPlGH.Statement.FieldInverseProgram

/-!
# Paid unpinning by one shared Boolean reference

For a complement-invariant fixed language, a checked source using its
two named unit pins reduces to one checked query over the old language
with equality and disequality. The raw writer prints a single extra
reference variable; the fixed-field recovery divides its answer by
two. No source variable or constraint occurrence is dropped.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem
open SymPlGH.Problem.CSP SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

abbrev BooleanCSPCaiFuComplementRelativePinQuery.Raw := RawInstance.complexityBitEncoding
open BooleanCSPCaiFuComplementRelativePinQuery

abbrev PinnedLanguage {K : Type} [Field K]
    (L : WeightedLanguage K 2) : WeightedLanguage K 2 :=
  (L.withPin (0 : Fin 2)).withPin (1 : Fin 2)

/-- The actual checked source-to-target printer has the exact raw
output of the composed standard-TM2 scan. -/
noncomputable def caiFuPinnedRelativeCheckedProgram
    {K : Type} [Field K] (L : WeightedLanguage K 2) :
    Program (CheckedRawCSP (PinnedLanguage L))
      (CheckedRawCSP (caiFuRelativePinLanguage L))
      (RawInstance.checkedComplexityBitEncoding
        (PinnedLanguage L).toIndexedArityFamily)
      (RawInstance.checkedComplexityBitEncoding
        (caiFuRelativePinLanguage L).toIndexedArityFamily) := by
  have hpoly : PolytimeComputable
      (RawInstance.checkedComplexityBitEncoding
        (PinnedLanguage L).toIndexedArityFamily)
      (RawInstance.checkedComplexityBitEncoding
        (caiFuRelativePinLanguage L).toIndexedArityFamily)
      (fun source : CheckedRawCSP (PinnedLanguage L) =>
        caiFuPinnedRelativeCheckedCode L source.val source.property) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun source : CheckedRawCSP (PinnedLanguage L) => source.val)
      (function := fun source : CheckedRawCSP (PinnedLanguage L) =>
        caiFuPinnedRelativeCheckedCode L source.val source.property)
      (raw := (caiFuPinnedRelativeRawProgram L.signatureCount).polytime)
    · intro _; rfl
    · intro source
      change Raw.encode
          ((caiFuPinnedRelativeRawProgram L.signatureCount).run source.val) =
        Raw.encode
          (caiFuPinnedRelativeCheckedCode L source.val source.property).val
      rw [caiFuPinnedRelativeCheckedCode_val]
  exact Program.ofPolytime _ _ _ hpoly

/-- The checked relative pin program computes the checked relative pin code. -/
@[simp] theorem caiFuPinnedRelativeCheckedProgram_run
    {K : Type} [Field K] (L : WeightedLanguage K 2)
    (source : CheckedRawCSP (PinnedLanguage L)) :
    (caiFuPinnedRelativeCheckedProgram L).run source =
      caiFuPinnedRelativeCheckedCode L source.val source.property := rfl

/-- Fixed-field recovery divides the one target answer by two. -/
noncomputable def caiFuPinnedRelativeRecoverProgram
    (P : Presentation 2) (L : WeightedLanguage P.K 2) :
    Program (CheckedRawCSP (PinnedLanguage L) × P.K) P.K
      (prodBitEncoding
        (RawInstance.checkedComplexityBitEncoding
          (PinnedLanguage L).toIndexedArityFamily)
        P.bitEncoding) P.bitEncoding := by
  let Source := RawInstance.checkedComplexityBitEncoding
    (PinnedLanguage L).toIndexedArityFamily
  let Input := prodBitEncoding Source P.bitEncoding
  let answer : Program (CheckedRawCSP (PinnedLanguage L) × P.K)
      P.K Input P.bitEncoding := projectSecond Source P.bitEncoding
  let two : Program (CheckedRawCSP (PinnedLanguage L) × P.K)
      P.K Input P.bitEncoding := constant Input P.bitEncoding 2
  exact P.divisionProgram.comp (answer.fanout two)

/-- The relative pin recovery program halves the answer. -/
@[simp] theorem caiFuPinnedRelativeRecoverProgram_run
    (P : Presentation 2) (L : WeightedLanguage P.K 2)
    (source : CheckedRawCSP (PinnedLanguage L)) (answer : P.K) :
    (caiFuPinnedRelativeRecoverProgram P L).run (source, answer) =
      answer / 2 := by
  simp [caiFuPinnedRelativeRecoverProgram]

/-- One-query structured reduction from both named pins to one shared
reference, with the factor two recovered in the original exact field. -/
noncomputable def caiFuPinnedRelativeStructuredQuery
    (P : Presentation 2) (L : WeightedLanguage P.K 2)
    (hcomplement : ∀ (label : Fin L.signatureCount)
      (word : Fin (L.arity label) → Fin 2),
      L.signature label (fun port => word port + 1) =
        L.signature label word) :
    StructuredFiniteQuery
      (RawInstance.checkedComplexityBitEncoding
        (PinnedLanguage L).toIndexedArityFamily)
      (RawInstance.checkedComplexityBitEncoding
        (caiFuRelativePinLanguage L).toIndexedArityFamily)
      P.bitEncoding P.bitEncoding
      (checkedRawCSPPartition (PinnedLanguage L))
      (checkedRawCSPPartition (caiFuRelativePinLanguage L)) :=
  ({ transformProgram := caiFuPinnedRelativeCheckedProgram L
     recoverProgram := caiFuPinnedRelativeRecoverProgram P L
     correct := fun source => by
       rw [caiFuPinnedRelativeRecoverProgram_run,
         caiFuPinnedRelativeCheckedProgram_run]
       change
         (((caiFuPinnedRelativeCheckedCode L source.val source.property).val).denoteWeighted
           (caiFuRelativePinLanguage L)
           (caiFuPinnedRelativeCheckedCode L source.val source.property).property).partitionFunction / 2 =
         (source.val.denoteWeighted (PinnedLanguage L)
           source.property).partitionFunction
       rw [caiFuPinnedRelativeCheckedCode_value L source.val
         source.property hcomplement]
       have htwo : (2 : P.K) ≠ 0 := by
         have hinj : Function.Injective (algebraMap ℚ P.K) :=
           (algebraMap ℚ P.K).injective
         intro hzero
         have hbad : (2 : ℚ) = 0 := hinj (by simpa using hzero)
         norm_num at hbad
       exact mul_div_cancel_left₀ _ htwo } :
    ProgramRecovery
      (RawInstance.checkedComplexityBitEncoding
        (PinnedLanguage L).toIndexedArityFamily)
      (RawInstance.checkedComplexityBitEncoding
        (caiFuRelativePinLanguage L).toIndexedArityFamily)
      P.bitEncoding P.bitEncoding
      (checkedRawCSPPartition (PinnedLanguage L))
      (checkedRawCSPPartition (caiFuRelativePinLanguage L))).toStructuredFiniteQuery 0

end SymPlGH.Bridge
