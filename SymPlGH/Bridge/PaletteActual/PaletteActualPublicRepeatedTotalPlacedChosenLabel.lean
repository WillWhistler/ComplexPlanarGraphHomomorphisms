module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedTotalNarrowChosenLabel
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedTotalPlacedProgram

/-!
# Chosen labels for the total repeated-scope placed factor

The same public factor source prints physical code and label words
through its nullary or positive narrow route and common global
placement. Both outputs match one chosen palette certificate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The program printing the labels of the placed factor of any repeated instance. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedTotalPlacedLabelWordsProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L) :
    Program (PublicRepeatedScopeInput L) (List (List Bool))
      (publicRepeatedScopeInputBitEncoding L)
      (listBitEncoding bitstringEncoding) := by
  let scope := publicRepeatedRouteInputProgram L
  let table := publicScopeFinitePermutationTableProgram.comp scope
  let direct := R.directRouteLabelWordsProgram.comp table
  let narrow := R.publicRepeatedTotalNarrowLabelWordsProgram P
  let inverse := R.inverseRouteLabelWordsProgram.comp table
  let first := (appendFramedList bitstringEncoding).comp
    (direct.fanout narrow)
  exact (appendFramedList bitstringEncoding).comp
    (first.fanout inverse)

/-- The placed label words program dispatches on whether the width is zero. -/
theorem FixedActualCSPRoutingResources.publicRepeatedTotalPlacedLabelWordsProgram_run_stage
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (input : PublicRepeatedScopeInput L) :
    let item := input.val.val.1
    let n := input.val.val.2
    let table : FinitePermutationTable :=
      ⟨n, (publicScopeRoutePerm item (n + 1)
        input.val.property : Fin (n + 1) → Fin (n + 1))⟩
    (R.publicRepeatedTotalPlacedLabelWordsProgram P).run input =
      (R.directRouteLabelWordsProgram).run table ++
      (R.publicRepeatedTotalNarrowLabelWordsProgram P).run input ++
      (R.inverseRouteLabelWordsProgram).run table := by
  rfl

/-- At width zero the placed label words program is the zero program. -/
theorem FixedActualCSPRoutingResources.publicRepeatedTotalPlacedLabelWordsProgram_run_zero
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (input : PublicRepeatedScopeInput L)
    (hzero : input.val.val.1.firstScope.length = 0) :
    (R.publicRepeatedTotalPlacedLabelWordsProgram P).run input =
      (R.publicRepeatedZeroPlacedLabelWordsProgram P).run
        ⟨input, hzero⟩ := by
  rw [R.publicRepeatedTotalPlacedLabelWordsProgram_run_stage,
    R.publicRepeatedTotalNarrowLabelWordsProgram_run_zero
      P input hzero]
  rfl

/-- At positive width the placed label words program is the positive program. -/
theorem FixedActualCSPRoutingResources.publicRepeatedTotalPlacedLabelWordsProgram_run_positive
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (input : PublicRepeatedScopeInput L)
    (hpositive : 0 < input.val.val.1.firstScope.length) :
    (R.publicRepeatedTotalPlacedLabelWordsProgram P).run input =
      (R.publicRepeatedPositivePlacedLabelWordsProgram P).run
        ⟨input, hpositive⟩ := by
  rw [R.publicRepeatedTotalPlacedLabelWordsProgram_run_stage,
    R.publicRepeatedTotalNarrowLabelWordsProgram_run_positive
      P input hpositive]
  rfl

/-- A public factor with any first-scope width emits matching
physical and chosen-label outputs. -/
theorem FixedActualCSPRoutingResources.exists_publicRepeatedTotalPlacedChosen
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (input : PublicRepeatedScopeInput L) :
    ∃ chosen : ChosenActualFixedWidthOperator P.palette
        (input.val.val.2 + 1),
      (R.publicRepeatedTotalPlacedProgram P
        signatureEncoding).run input = chosen.actual.asAnyWidth ∧
      (R.publicRepeatedTotalPlacedLabelWordsProgram P).run input =
        chosen.labelWords := by
  by_cases hzero : input.val.val.1.firstScope.length = 0
  · obtain ⟨chosen, hcode, hlabels⟩ :=
      R.exists_publicRepeatedZeroPlacedChosen P
        signatureEncoding ⟨input, hzero⟩
    refine ⟨chosen, ?_, ?_⟩
    · rw [R.publicRepeatedTotalPlacedProgram_run_zero
        P signatureEncoding input hzero]
      exact hcode
    · rw [R.publicRepeatedTotalPlacedLabelWordsProgram_run_zero
        P input hzero]
      exact hlabels
  · have hpositive : 0 < input.val.val.1.firstScope.length :=
      Nat.pos_of_ne_zero hzero
    obtain ⟨chosen, hcode, hlabels⟩ :=
      R.exists_publicRepeatedPositivePlacedChosen P
        signatureEncoding ⟨input, hpositive⟩
    refine ⟨chosen, ?_, ?_⟩
    · rw [R.publicRepeatedTotalPlacedProgram_run_positive
        P signatureEncoding input hpositive]
      exact hcode
    · rw [R.publicRepeatedTotalPlacedLabelWordsProgram_run_positive
        P input hpositive]
      exact hlabels

end SymPlGH.Bridge
