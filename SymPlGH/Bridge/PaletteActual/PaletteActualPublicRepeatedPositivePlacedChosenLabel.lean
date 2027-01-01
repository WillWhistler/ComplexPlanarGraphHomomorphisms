module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedPositiveNarrowChosenLabel
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Costed labels for a positive repeated factor at global width

The narrow route labels sit between the two global permutation route
label rows. This mirrors the exact physical sandwich writer.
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

/-- The program printing the labels of a positive repeated factor at global width. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedPositivePlacedLabelWordsProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L) :
    Program (PublicRepeatedPositiveInput L) (List (List Bool))
      (publicRepeatedPositiveInputBitEncoding L)
      (listBitEncoding bitstringEncoding) := by
  let scope := publicRepeatedPositiveRouteInputProgram L
  let table := publicScopeFinitePermutationTableProgram.comp scope
  let direct := R.directRouteLabelWordsProgram.comp table
  let narrow := R.publicRepeatedPositiveNarrowLabelWordsProgram P
  let inverse := R.inverseRouteLabelWordsProgram.comp table
  let first := (appendFramedList bitstringEncoding).comp
    (direct.fanout narrow)
  exact (appendFramedList bitstringEncoding).comp
    (first.fanout inverse)

/-- The placed label words program computes the label words of a placed constraint. -/
@[simp] theorem FixedActualCSPRoutingResources.publicRepeatedPositivePlacedLabelWordsProgram_run
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (input : PublicRepeatedPositiveInput L) :
    let item := input.val.val.val.1
    let n := input.val.val.val.2
    let table : FinitePermutationTable :=
      ⟨n, (publicScopeRoutePerm item (n + 1)
        input.val.val.property : Fin (n + 1) → Fin (n + 1))⟩
    (R.publicRepeatedPositivePlacedLabelWordsProgram P).run input =
      (R.directRouteLabelWordsProgram).run table ++
      (R.publicRepeatedPositiveNarrowLabelWordsProgram P).run input ++
      (R.inverseRouteLabelWordsProgram).run table := by
  rfl

/-- The routing resources give a placed operator for a positive repeated scope. -/
theorem FixedActualCSPRoutingResources.exists_publicRepeatedPositivePlacedChosen
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (input : PublicRepeatedPositiveInput L) :
    ∃ chosen : ChosenActualFixedWidthOperator P.palette
        (input.val.val.val.2 + 1),
      (R.publicRepeatedPositivePlacedProgram P
        signatureEncoding).run input = chosen.actual.asAnyWidth ∧
      (R.publicRepeatedPositivePlacedLabelWordsProgram P).run input =
        chosen.labelWords := by
  let item := input.val.val.val.1
  let n := input.val.val.val.2
  obtain ⟨narrow, hnarrow, hnarrowLabels⟩ :=
    R.exists_publicRepeatedPositiveNarrowChosen P
      signatureEncoding input
  obtain ⟨chosen, hplaced, hplacedLabels⟩ :=
    R.exists_chosenPublicFixedPlacement signatureEncoding
      item n input.val.val.property narrow
  refine ⟨chosen, ?_, ?_⟩
  · change (publicFixedInversePlacementWriter P.palette
      signatureEncoding R.crossing R.inverseCrossing
      R.crossing.val.itemCount
      R.inverseCrossing.val.itemCount).run
        (input.val.val,
          (R.publicRepeatedPositiveNarrowProgram P
            signatureEncoding).run input) = _
    rw [hnarrow]
    exact hplaced
  · rw [R.publicRepeatedPositivePlacedLabelWordsProgram_run,
      hnarrowLabels]
    exact hplacedLabels.symm

end SymPlGH.Bridge
