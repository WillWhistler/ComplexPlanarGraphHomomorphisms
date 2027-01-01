module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicDistinctSeedLabel
public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedCSPResources
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicFixedInversePlacement

/-!
# Chosen labels for fixed global placement of any narrow factor

The narrow chosen certificate may come from a repeated-scope fold.
Identity padding adds no labels; the two fixed permutation routes
contribute source-computable label words around the narrow words.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Problem
open SymPlGH.Problem.CSP

variable {F : Type} [Field F] {d : ℕ}

private theorem castFixedPlaced_actual
    {palette : Palette F d} {first second : ℕ}
    (h : first = second)
    (entry : ChosenActualFixedWidthOperator palette first) :
    (h ▸ entry).actual.asAnyWidth = entry.actual.asAnyWidth := by
  cases h
  rfl

private theorem castFixedPlaced_labelWords
    {palette : Palette F d} {first second : ℕ}
    (h : first = second)
    (entry : ChosenActualFixedWidthOperator palette first) :
    (h ▸ entry).labelWords = entry.labelWords := by
  cases h
  rfl

/-- The exact physical fixed placement of any chosen narrow factor
has a chosen global certificate with the displayed label order. -/
theorem FixedActualCSPRoutingResources.exists_chosenPublicFixedPlacement
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (item : RawConstraint) (n : ℕ)
    (hbound : ∀ value ∈ item.scope, value < n + 1)
    (narrow : ChosenActualFixedWidthOperator palette
      item.firstScope.length) :
    let table : FinitePermutationTable :=
      ⟨n, (publicScopeRoutePerm item (n + 1)
        hbound : Fin (n + 1) → Fin (n + 1))⟩
    ∃ chosen : ChosenActualFixedWidthOperator palette (n + 1),
      (publicFixedInversePlacementWriter palette signatureEncoding
        R.crossing R.inverseCrossing R.crossing.val.itemCount
        R.inverseCrossing.val.itemCount).run
          (⟨(item, n), hbound⟩, narrow.actual.asAnyWidth) =
        chosen.actual.asAnyWidth ∧
      chosen.labelWords =
        (R.directRouteLabelWordsProgram).run table ++
        narrow.labelWords ++
        (R.inverseRouteLabelWordsProgram).run table := by
  dsimp only
  let table : FinitePermutationTable :=
    ⟨n, (publicScopeRoutePerm item (n + 1)
      hbound : Fin (n + 1) → Fin (n + 1))⟩
  let source := (((table, n + 1), R.crossing.asAnyWidth),
    R.crossing.val.itemCount)
  have hrow := publicScopeRouteRow_length item (n + 1) hbound
  have hle : item.firstScope.length ≤ n + 1 := by
    unfold publicScopeRouteRow at hrow
    simp only [List.length_append] at hrow
    omega
  let padding := n + 1 - item.firstScope.length
  have hwidth : item.firstScope.length + padding = n + 1 := by
    dsimp only [padding]
    omega
  obtain ⟨route, hrouteRun, hrouteLabels⟩ :=
    R.exists_directRouteWithPrintedLabels signatureEncoding n
      (publicScopeRoutePerm item (n + 1) hbound)
  obtain ⟨inverse, hinverseRun, hinverseLabels⟩ :=
    R.exists_inverseRouteWithPrintedLabels signatureEncoding n
      (publicScopeRoutePerm item (n + 1) hbound)
  obtain ⟨padded, hpaddedRun, hpaddedLabels⟩ :=
    exists_chosenRightPadding narrow signatureEncoding padding
  let padded' : ChosenActualFixedWidthOperator palette (n + 1) :=
    hwidth ▸ padded
  have hpadded :
      (actualDiagonalRightPaddingProgram palette
        signatureEncoding).run
          (narrow.actual.asAnyWidth, padding) =
        padded'.actual.asAnyWidth := by
    rw [hpaddedRun]
    exact (castFixedPlaced_actual hwidth padded).symm
  have hpaddedLabels' : padded'.labelWords = narrow.labelWords := by
    rw [castFixedPlaced_labelWords hwidth padded, hpaddedLabels]
  have hroute :
      ((actualPermutationTableDirectProgram palette
        signatureEncoding).run source).2 =
          route.actual.asAnyWidth :=
    congrArg Prod.snd hrouteRun
  obtain ⟨result, hresult, hresultLabels⟩ :=
    exists_chosenPermutationSandwich signatureEncoding source
      route padded' inverse hroute
  refine ⟨result, ?_, ?_⟩
  · rw [publicFixedInversePlacementWriter_run,
      publicConstraintPlacementWriter_run,
      actualPermutationTableConstraintPlacementProgram_run,
      hpadded]
    have hinverse :
        ((actualPermutationTableInverseWriter palette
          signatureEncoding R.inverseCrossing
          R.inverseCrossing.val.itemCount).run
            (table, n + 1)).2 =
          inverse.actual.asAnyWidth :=
      congrArg Prod.snd hinverseRun
    rw [hinverse]
    exact hresult
  · rw [hresultLabels, hpaddedLabels']
    rw [← hrouteLabels, ← hinverseLabels]

end SymPlGH.Bridge
