module

public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedTerminalItemBudget
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicFixedInversePlacement

/-!
# Structural item budget for fixed-resource global placement

Any supplied narrow actual diagonal is padded and conjugated onto a
public global cable by fixed direct and reciprocal crossing gadgets.
The physical output has a bound linear in the narrow item count plus
the two width-dependent route budgets. The bound concerns the actual
printed code, including any circle field.
-/

@[expose] public section

namespace SymPlGH.Bridge


open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}

/-- The fixed-resource placement writer adds at most the two global
permutation routes and four structural items per padded wire. -/
theorem publicFixedInversePlacementWriter_itemCount_le
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (crossing inverseCrossing :
      ActualPaletteFixedWidthOperator palette 2)
    (item : RawConstraint) (n : ℕ)
    (hbound : ∀ value ∈ item.scope, value < n + 1)
    (table : (Fin item.firstScope.length → Domain d) → F)
    (narrow : ActualPaletteFixedWidthOperator palette
      item.firstScope.length)
    (hnarrow : narrow.val.operatorMatrix = Matrix.diagonal table) :
    (((publicFixedInversePlacementWriter palette
      signatureEncoding crossing inverseCrossing
      crossing.val.itemCount inverseCrossing.val.itemCount).run
        (⟨(item, n), hbound⟩,
          narrow.asAnyWidth)).val.2).itemCount ≤
      actualTableRouteItemBound (n + 1)
          crossing.val.itemCount + narrow.val.itemCount +
        4 * (n + 1) +
      actualTableRouteItemBound (n + 1)
        inverseCrossing.val.itemCount := by
  let permutation := publicScopeRoutePerm item (n + 1) hbound
  obtain ⟨route, hroute, hrouteCount⟩ :=
    actualPermutationTableDirectProgram_itemCount
      palette signatureEncoding n crossing.val.itemCount
      permutation crossing.val crossing.property le_rfl
  obtain ⟨inverse, hinverse, hinverseCount⟩ :=
    actualPermutationTableInverseWriter_itemCount
      palette signatureEncoding n inverseCrossing.val.itemCount
      permutation inverseCrossing.val
      inverseCrossing.property le_rfl
  have hrouteCode :
      ((actualPermutationTableDirectProgram palette
        signatureEncoding).run
          (((⟨n, (permutation : Fin (n + 1) → Fin (n + 1))⟩,
              n + 1), crossing.asAnyWidth),
            crossing.val.itemCount)).2 = route.asAnyWidth :=
    congrArg Prod.snd hroute
  have hinverseCode :
      ((actualPermutationTableInverseWriter palette
        signatureEncoding inverseCrossing
        inverseCrossing.val.itemCount).run
          (⟨n, (permutation : Fin (n + 1) → Fin (n + 1))⟩,
            n + 1)).2 = inverse.asAnyWidth :=
    congrArg Prod.snd hinverse
  have hle : item.firstScope.length ≤ n + 1 := by
    have hrow := publicScopeRouteRow_length item (n + 1) hbound
    unfold publicScopeRouteRow at hrow
    simp only [List.length_append] at hrow
    omega
  have hwidth : item.firstScope.length +
      ((n + 1) - item.firstScope.length) = n + 1 := by omega
  have hcount :=
    actualPermutationTableConstraintPlacementProgram_itemCount_le
      palette signatureEncoding n item.firstScope.length
      ((n + 1) - item.firstScope.length)
      crossing.val.itemCount hwidth permutation crossing.val
      crossing.property route hrouteCode table narrow hnarrow inverse
  have hprinted :
      (publicFixedInversePlacementWriter palette
        signatureEncoding crossing inverseCrossing
        crossing.val.itemCount inverseCrossing.val.itemCount).run
          (⟨(item, n), hbound⟩, narrow.asAnyWidth) =
      (actualPermutationTableConstraintPlacementProgram palette
        signatureEncoding).run
          (((((⟨n, (permutation : Fin (n + 1) →
              Fin (n + 1))⟩, n + 1), crossing.asAnyWidth),
              crossing.val.itemCount),
            (narrow.asAnyWidth,
              (n + 1) - item.firstScope.length)),
            inverse.asAnyWidth) := by
    rw [publicFixedInversePlacementWriter_run, hinverseCode,
      publicConstraintPlacementWriter_run]
    rfl
  rw [hprinted]
  have hcount' :
      (((actualPermutationTableConstraintPlacementProgram palette
        signatureEncoding).run
          (((((⟨n, (permutation : Fin (n + 1) →
              Fin (n + 1))⟩, n + 1), crossing.asAnyWidth),
              crossing.val.itemCount),
            (narrow.asAnyWidth,
              (n + 1) - item.firstScope.length)),
            inverse.asAnyWidth)).val.2).itemCount ≤
        route.val.itemCount + narrow.val.itemCount +
          4 * ((n + 1) - item.firstScope.length) +
          inverse.val.itemCount := by
    simpa [actualTwoWireCrossingAsAnyWidth,
      ActualPaletteFixedWidthOperator.asAnyWidth] using hcount
  have hrouteBound : route.val.itemCount ≤
      actualTableRouteItemBound (n + 1)
        crossing.val.itemCount := by
    simpa only [actualTableRouteItemBound,
      show n + 1 - 1 = n by omega] using hrouteCount
  have hinverseBound : inverse.val.itemCount ≤
      actualTableRouteItemBound (n + 1)
        inverseCrossing.val.itemCount := by
    simpa only [actualTableRouteItemBound,
      show n + 1 - 1 = n by omega] using hinverseCount
  omega

end SymPlGH.Bridge
