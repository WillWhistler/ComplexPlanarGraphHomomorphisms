module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPermutationTableDiagonalSandwichProgram

/-!
# Exact matrix law for a costed diagonal routing sandwich

The projective inverse is a *supplied complete actual gadget code* with
its matrix equation as an erased proof. This costed interface does not
claim that finite planar type computes the inverse code. It is the
source-paid physical step used when placing a realisable diagonal
constraint on selected wires of a planar cable.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity

variable {F : Type} [Field F] {d : ℕ}

/-- A diagonal moves through a weighted coordinate permutation with
its input arguments permuted. Crossing amplitudes cancel pointwise, so
this identity itself needs no nonzero-weight assumption. -/
theorem diagonal_mul_weightedCoordinatePermutationMatrix
    {width : ℕ}
    (permutation : Equiv.Perm (Fin width))
    (amplitude : (Fin width → Domain d) → F)
    (table : (Fin width → Domain d) → F) :
    Matrix.diagonal table *
        weightedCoordinatePermutationMatrix permutation amplitude =
      weightedCoordinatePermutationMatrix permutation amplitude *
        Matrix.diagonal (fun input => table (input ∘ permutation)) := by
  classical
  ext row column
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal,
    weightedCoordinatePermutationMatrix]
  by_cases h : row = column ∘ permutation
  · subst row
    simp [mul_comm]
  · simp [h]

/-- The public standard TM2 constructs the routed diagonal as an
actual fixed-palette gadget. The projective inverse and diagonal codes
are supplied as complete actual width-`n+1` gadgets; the crossing
budget is source-paid in unary. -/
theorem actualPermutationTableDiagonalSandwichProgram_matrix
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n localBudget : ℕ)
    (permutation : Equiv.Perm (Fin (n + 1)))
    (weight : Domain d → Domain d → F)
    (hweight : ∀ x y, weight x y ≠ 0)
    (crossing : OrderedGadget F d (2 + 2))
    (hactual : crossing ∈
      (paletteRectangularGadgetClass palette).allowed 2 2)
    (hmatrix : crossing.rectangularOperatorMatrix =
      weightedSwapMatrix weight)
    (hlocal : crossing.itemCount ≤ localBudget)
    (table : (Fin (n + 1) → Domain d) → F)
    (diagonal inverse :
      ActualPaletteFixedWidthOperator palette (n + 1))
    (hdiagonal : diagonal.val.operatorMatrix = Matrix.diagonal table)
    (scalar : Fˣ)
    (hinverse : inverse.val.operatorMatrix *
        adjacentWordMatrix weight
          ((adjacentWordOfTable n permutation).map
            (adjacentSlotOfFin n)) =
          (scalar : F) •
            (1 : Matrix (Fin (n + 1) → Domain d)
              (Fin (n + 1) → Domain d) F)) :
    ∃ result : ActualPaletteFixedWidthOperator palette (n + 1),
      (actualPermutationTableDiagonalSandwichProgram palette
        signatureEncoding).run
          (((((⟨n, (permutation : Fin (n + 1) → Fin (n + 1))⟩,
              n + 1),
              actualTwoWireCrossingAsAnyWidth crossing hactual),
              localBudget), diagonal.asAnyWidth),
              inverse.asAnyWidth) = result.asAnyWidth ∧
      result.val.operatorMatrix =
        (scalar : F) • Matrix.diagonal
          (fun input : Fin (n + 1) → Domain d =>
            table (input ∘ permutation)) ∧
      ∀ input : Fin (n + 1) → Domain d,
        adjacentWordAmplitude weight
          ((adjacentWordOfTable n permutation).map
            (adjacentSlotOfFin n)) input ≠ 0 := by
  obtain ⟨route, hroute, hrouteEntries⟩ :=
    actualPermutationTableDirectProgram_matrix
      palette signatureEncoding n localBudget permutation weight
      crossing hactual hmatrix hlocal
  have hrouteMatrix : route.val.operatorMatrix =
      adjacentWordMatrix weight
        ((adjacentWordOfTable n permutation).map
          (adjacentSlotOfFin n)) := by
    ext row column
    rw [hrouteEntries row column, adjacentWordMatrix_apply,
      adjacentWordAssignment_fin_slots,
      (adjacentWordOfTable_correct n permutation).1]
  have hrouteWeighted : route.val.operatorMatrix =
      weightedCoordinatePermutationMatrix permutation
        (adjacentWordAmplitude weight
          ((adjacentWordOfTable n permutation).map
            (adjacentSlotOfFin n))) := by
    ext row column
    exact hrouteEntries row column
  let firstAny :=
    (actualPaletteAnyWidthWordStepProgram palette
      signatureEncoding).run
        (route.asAnyWidth, diagonal.asAnyWidth)
  have hfirstValue : firstAny.val =
      (⟨n + 1, route.val.verticalCompose diagonal.val⟩ :
        AnyWidthOperator F d) :=
    actualPaletteAnyWidthWordStepProgram_run_sameWidth
      palette signatureEncoding (n + 1) route.val diagonal.val
      route.property diagonal.property
  have hfirstActual : route.val.verticalCompose diagonal.val ∈
      (paletteRectangularGadgetClass palette).allowed
        (n + 1) (n + 1) := by
    have h := firstAny.property
    rw [hfirstValue] at h
    exact h
  let first : ActualPaletteFixedWidthOperator palette (n + 1) :=
    ⟨route.val.verticalCompose diagonal.val, hfirstActual⟩
  have hfirst : firstAny = first.asAnyWidth := by
    apply Subtype.ext
    exact hfirstValue
  let lastAny :=
    (actualPaletteAnyWidthWordStepProgram palette
      signatureEncoding).run
        (first.asAnyWidth, inverse.asAnyWidth)
  have hlastValue : lastAny.val =
      (⟨n + 1, first.val.verticalCompose inverse.val⟩ :
        AnyWidthOperator F d) :=
    actualPaletteAnyWidthWordStepProgram_run_sameWidth
      palette signatureEncoding (n + 1) first.val inverse.val
      first.property inverse.property
  have hlastActual : first.val.verticalCompose inverse.val ∈
      (paletteRectangularGadgetClass palette).allowed
        (n + 1) (n + 1) := by
    have h := lastAny.property
    rw [hlastValue] at h
    exact h
  let result : ActualPaletteFixedWidthOperator palette (n + 1) :=
    ⟨first.val.verticalCompose inverse.val, hlastActual⟩
  have hlast : lastAny = result.asAnyWidth := by
    apply Subtype.ext
    exact hlastValue
  refine ⟨result, ?_, ?_, ?_⟩
  · rw [actualPermutationTableDiagonalSandwichProgram_run, hroute]
    change (actualPaletteAnyWidthWordStepProgram palette
      signatureEncoding).run (firstAny, inverse.asAnyWidth) = _
    rw [hfirst]
    exact hlast
  · change (first.val.verticalCompose inverse.val).operatorMatrix = _
    rw [OrderedGadget.operatorMatrix_verticalCompose,
      show first.val.operatorMatrix =
          diagonal.val.operatorMatrix * route.val.operatorMatrix from
        OrderedGadget.operatorMatrix_verticalCompose
          route.val diagonal.val]
    rw [hdiagonal, hrouteWeighted]
    calc
      inverse.val.operatorMatrix *
          (Matrix.diagonal table *
            weightedCoordinatePermutationMatrix permutation
              (adjacentWordAmplitude weight
                ((adjacentWordOfTable n permutation).map
                  (adjacentSlotOfFin n)))) =
        inverse.val.operatorMatrix *
          (weightedCoordinatePermutationMatrix permutation
              (adjacentWordAmplitude weight
                ((adjacentWordOfTable n permutation).map
                  (adjacentSlotOfFin n))) *
            Matrix.diagonal (fun input =>
              table (input ∘ permutation))) := by
          rw [diagonal_mul_weightedCoordinatePermutationMatrix]
      _ = (inverse.val.operatorMatrix *
          route.val.operatorMatrix) *
            Matrix.diagonal (fun input =>
              table (input ∘ permutation)) := by
          rw [← hrouteWeighted]
          rw [mul_assoc]
      _ = (scalar : F) • Matrix.diagonal
          (fun input => table (input ∘ permutation)) := by
          rw [hrouteMatrix, hinverse]
          simp
  · intro input
    exact adjacentWordAmplitude_ne_zero weight hweight _ input

end SymPlGH.Bridge
