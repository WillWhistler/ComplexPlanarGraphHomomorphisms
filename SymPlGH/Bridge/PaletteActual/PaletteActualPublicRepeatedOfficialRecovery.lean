module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedScalarSource
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedExactScalarTrace
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedOfficialSource

/-!
# Exact one-query recovery for unrestricted repeated-scope CSP

The source-paid physical word has the exact CSP value multiplied by
the nonzero product of its costedly printed field scalars. The official
query and recovery machine use precisely this word and scalar packet.
-/

@[expose] public section

namespace SymPlGH.Bridge

set_option maxRecDepth 4096

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

private theorem product_ne_zero_of_all_ne_zero
    {F : Type} [Field F] (entries : List F)
    (h : ∀ value ∈ entries, value ≠ 0) : entries.prod ≠ 0 := by
  induction entries with
  | nil => simp
  | cons value rest ih =>
      simp only [List.prod_cons]
      exact mul_ne_zero (h value (by simp))
        (ih (by intro x hx; exact h x (by simp [hx])))

/-- The scalar packet of a repeated source is exact. -/
theorem FixedActualCSPRoutingResources.publicRepeatedScalarPacket_exact
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : PublicRepeatedInstanceInput L) :
    let packet :=
      (R.publicRepeatedScalarLabelledWordProgram P signatureEncoding).run source
    packet.2.prod ≠ 0 ∧
      (actualWordClosedResult P signatureEncoding
        packet.1.val.1.val.1).val.evaluate Fin.elim0 =
        packet.2.prod *
          (source.val.denoteWeighted L
            source.property.2).partitionFunction := by
  dsimp only
  obtain ⟨product, hfold, htrace⟩ :=
    R.publicRepeatedSourcePaidTrace_exactScalar P signatureEncoding source
  have hrawTrace :
      (actualWordClosedResult P signatureEncoding
        (((R.repeatedSourceCapProgram signatureEncoding).run source,
            (actualPaletteAnyWidthIdentityProgramRawBacked P.palette
              signatureEncoding).run source.val.variableCount),
          (R.publicRepeatedFactorRowProgram P signatureEncoding).run source)).val.evaluate
          Fin.elim0 =
        ((R.publicRepeatedScalarRowProgram P).run source).prod *
          (source.val.denoteWeighted L
            source.property.2).partitionFunction := by
    unfold actualWordClosedResult
    rw [hfold]
    exact htrace
  have hscalar := R.publicRepeatedScalarRow_nonzero P source
  have hprod := product_ne_zero_of_all_ne_zero
    ((R.publicRepeatedScalarRowProgram P).run source) hscalar
  constructor
  · rw [R.publicRepeatedScalarLabelledWordProgram_run]
    exact hprod
  · rw [R.publicRepeatedScalarLabelledWordProgram_run]
    rw [R.publicRepeatedCircleBoundedWordProgram_run_val]
    rw [R.publicRepeatedLabelledWordProgram_run_val]
    exact hrawTrace

/-- A standard-TM2 recovery program whose only dynamic input is the
public source instance and one official oracle answer. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedOfficialRecoveryProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    Program (PublicRepeatedInstanceInput L × P.K) P.K
      (prodBitEncoding (publicRepeatedInstanceInputBitEncoding L)
        (valueBitEncoding P))
      (valueBitEncoding P) := by
  let I := publicRepeatedInstanceInputBitEncoding L
  let V := valueBitEncoding P
  let source := projectFirst I V
  let answer := projectSecond I V
  let packet := (R.publicRepeatedScalarLabelledWordProgram P
    signatureEncoding).comp source
  exact (scalarLabelledActualWordRecoveryProgram P
    signatureEncoding).comp (packet.fanout answer)

/-- The official recovery program applies the scalar recovery of the labelled word. -/
@[simp] theorem FixedActualCSPRoutingResources.publicRepeatedOfficialRecoveryProgram_run
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : PublicRepeatedInstanceInput L) (answer : P.K) :
    (R.publicRepeatedOfficialRecoveryProgram P signatureEncoding).run
      (source, answer) =
    (scalarLabelledActualWordRecoveryProgram P signatureEncoding).run
      ((R.publicRepeatedScalarLabelledWordProgram P
        signatureEncoding).run source, answer) := rfl

/-- Applied to the Holant value of the official query, the official recovery program returns the
    partition function of the repeated instance. -/
theorem FixedActualCSPRoutingResources.publicRepeatedOfficialRecovery_exact
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : PublicRepeatedInstanceInput L) :
    (R.publicRepeatedOfficialRecoveryProgram P signatureEncoding).run
      (source,
        holant P.palette
          ((R.publicRepeatedOfficialQueryProgram P signatureEncoding).run
            source).val) =
      (source.val.denoteWeighted L
        source.property.2).partitionFunction := by
  obtain ⟨hscalar, htrace⟩ :=
    R.publicRepeatedScalarPacket_exact P signatureEncoding source
  rw [R.publicRepeatedOfficialRecoveryProgram_run]
  have hquery :
      (R.publicRepeatedOfficialQueryProgram P signatureEncoding).run source =
        (scalarLabelledActualWordOfficialQueryProgram P
          signatureEncoding).run
          ((R.publicRepeatedScalarLabelledWordProgram P
            signatureEncoding).run source) := by
    rw [R.publicRepeatedOfficialQueryProgram_run,
      scalarLabelledActualWordOfficialQueryProgram_run]
    rw [R.publicRepeatedScalarLabelledWordProgram_run,
      R.publicRepeatedCircleBoundedWordProgram_run_val]
  rw [hquery]
  exact scalarLabelledActualWordRecovery_exact P signatureEncoding
    ((R.publicRepeatedScalarLabelledWordProgram P signatureEncoding).run source)
    _ hscalar htrace

end SymPlGH.Bridge
