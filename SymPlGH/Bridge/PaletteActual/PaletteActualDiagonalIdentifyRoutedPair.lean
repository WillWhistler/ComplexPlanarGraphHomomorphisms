module

public import SymPlGH.Bridge.PaletteActual.PaletteActualDiagonalIdentifyLastCode
public import SymPlGH.Bridge.PaletteActual.PaletteActualPermutationTableConstraintPlacementMatrix

/-!
# One routed repeated argument of an actual diagonal constraint

The finite permutation is a supplied physical route. After routing the
chosen pair to the final two cable wires, the checked curl construction
identifies them. The route scalar and inverse-curl scalar both remain in
the exact matrix equation.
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

/-- One supplied physical permutation route followed by the source-paid
actual identification code. This theorem accepts the already printed
route output, so it applies to any source-paid route compiler with the
stated exact scalar equation. -/
theorem actualIdentifyLastCode_routed_scalar_matrix
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (left : ℕ)
    (weight : Domain d → Domain d → F)
    (hweight : ∀ x y, weight x y ≠ 0)
    (crossing : OrderedGadget F d (2 + 2))
    (hactual : crossing ∈
      (paletteRectangularGadgetClass palette).allowed 2 2)
    (hmatrix : crossing.rectangularOperatorMatrix =
      weightedSwapMatrix weight)
    (permutation : Equiv.Perm (Fin (left + 2)))
    (table : (Fin (left + 2) → Domain d) → F)
    (routed : ActualPaletteFixedWidthOperator palette (left + 2))
    (routeScalar : F)
    (hrouted : routed.val.operatorMatrix =
      routeScalar • Matrix.diagonal
        (fun input => table (input ∘ permutation)))
    (inverseCurl : ActualPaletteFixedWidthOperator palette (left + 1))
    (curlScalar : F)
    (hinverseCurl : inverseCurl.val.operatorMatrix =
      curlScalar • Matrix.diagonal
        (fun assignment : Fin (left + 1) → Domain d =>
          (adjacentCurlTable left weight assignment)⁻¹)) :
    (actualIdentifyLastCode palette signatureEncoding left
      crossing hactual routed inverseCurl).val.operatorMatrix =
        (curlScalar * routeScalar) • Matrix.diagonal
          (fun assignment : Fin (left + 1) → Domain d =>
            table ((Fin.snoc assignment
              (assignment (Fin.last left))) ∘ permutation)) := by
  classical
  have hrouted' : routed.val.operatorMatrix =
      Matrix.diagonal (fun input : Fin (left + 2) → Domain d =>
        routeScalar * table (input ∘ permutation)) := by
    rw [hrouted]
    ext row column
    simp only [Matrix.smul_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  rw [actualIdentifyLastCode_matrix palette signatureEncoding left
    weight hweight crossing hactual hmatrix _ routed hrouted'
    inverseCurl curlScalar hinverseCurl]
  ext row column
  simp only [Matrix.smul_apply, Matrix.diagonal_apply]
  by_cases h : row = column
  · subst column
    simp [diagonalIdentifyLastTable, mul_assoc]
  · simp [h]

/-- A concrete public permutation-table placement followed by one
repeated-argument identification. The full crossing, route-inverse,
narrow diagonal, and inverse-curl codes are present in the input. The
two projective scalars are multiplied, never erased. -/
theorem actualPermutationTableConstraintIdentifyPair_matrix
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (left localBudget : ℕ)
    (permutation : Equiv.Perm (Fin (left + 2)))
    (weight : Domain d → Domain d → F)
    (hweight : ∀ x y, weight x y ≠ 0)
    (crossing : OrderedGadget F d (2 + 2))
    (hactual : crossing ∈
      (paletteRectangularGadgetClass palette).allowed 2 2)
    (hmatrix : crossing.rectangularOperatorMatrix =
      weightedSwapMatrix weight)
    (hlocal : crossing.itemCount ≤ localBudget)
    (table : (Fin (left + 2) → Domain d) → F)
    (narrow : ActualPaletteFixedWidthOperator palette (left + 2))
    (hnarrow : narrow.val.operatorMatrix = Matrix.diagonal table)
    (routeInverse : ActualPaletteFixedWidthOperator palette (left + 2))
    (routeScalar : Fˣ)
    (hrouteInverse : routeInverse.val.operatorMatrix *
        adjacentWordMatrix weight
          ((adjacentWordOfTable (left + 1) permutation).map
            (adjacentSlotOfFin (left + 1))) =
          (routeScalar : F) •
            (1 : Matrix (Fin (left + 2) → Domain d)
              (Fin (left + 2) → Domain d) F))
    (inverseCurl : ActualPaletteFixedWidthOperator palette (left + 1))
    (curlScalar : F)
    (hinverseCurl : inverseCurl.val.operatorMatrix =
      curlScalar • Matrix.diagonal
        (fun assignment : Fin (left + 1) → Domain d =>
          (adjacentCurlTable left weight assignment)⁻¹)) :
    ∃ routed : ActualPaletteFixedWidthOperator palette (left + 2),
      (actualPermutationTableConstraintPlacementProgram palette
        signatureEncoding).run
          (((((⟨left + 1,
              (permutation : Fin (left + 2) → Fin (left + 2))⟩,
              left + 2),
              actualTwoWireCrossingAsAnyWidth crossing hactual),
              localBudget), (narrow.asAnyWidth, 0)),
              routeInverse.asAnyWidth) = routed.asAnyWidth ∧
      (actualIdentifyLastCode palette signatureEncoding left
        crossing hactual routed inverseCurl).val.operatorMatrix =
          (curlScalar * (routeScalar : F)) • Matrix.diagonal
            (fun assignment : Fin (left + 1) → Domain d =>
              table ((Fin.snoc assignment
                (assignment (Fin.last left))) ∘ permutation)) := by
  have hwidth : (left + 2) + 0 = (left + 1) + 1 := by omega
  obtain ⟨routed, hrun, hmatrixRouted⟩ :=
    actualPermutationTableConstraintPlacementProgram_matrix
      palette signatureEncoding (left + 1) (left + 2) 0
      localBudget hwidth permutation weight hweight crossing
      hactual hmatrix hlocal table narrow hnarrow routeInverse
      routeScalar hrouteInverse
  refine ⟨routed, ?_, ?_⟩
  · exact hrun
  · have htable :
        (fun input : Fin (left + 2) → Domain d =>
          table ((input ∘ permutation) ∘
            Fin.cast hwidth ∘ Fin.castAdd 0)) =
          fun input => table (input ∘ permutation) := by
      funext input
      congr 1
    rw [htable] at hmatrixRouted
    exact actualIdentifyLastCode_routed_scalar_matrix
      palette signatureEncoding left weight hweight crossing
      hactual hmatrix permutation table routed (routeScalar : F)
      hmatrixRouted inverseCurl curlScalar hinverseCurl

end SymPlGH.Bridge
