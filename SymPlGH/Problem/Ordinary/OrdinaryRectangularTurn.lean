module

public import SymPlGH.Problem.Ordinary.OrdinaryRectangularValue
public import SymPlGH.Problem.Ordinary.OrdinaryBoundaryPowerLabels

/-!
# Turning and conjugating ordinary rectangles

The reflected contour interchanges the old input and output
without changing either slot order. Replacing each original
interaction by its complementary positive bundle provides the
adjoint up to its measured scalar.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH.TwoSorted (operatorContour)
open scoped Matrix Classical

variable {C K : Type} [Fintype C] [Field K] {a b : ℕ}

omit [Fintype C] [Field K] in
private theorem ordinaryRectangularTensor_transpose (T : Matrix (Fin b → C) (Fin a → C) K)
    (p : Fin (b+a) → C) :
    ordinaryRectangularTensor Tᵀ p =
      ordinaryRectangularTensor T ((p ∘ Fin.cast (Nat.add_comm a b)) ∘ Fin.rev) := by
  have left (j : Fin b) : Fin.cast (Nat.add_comm a b) (Fin.natAdd a j).rev =
      Fin.castAdd a j.rev := by
    apply Fin.ext
    simp only [Fin.val_cast, Fin.val_rev, Fin.val_castAdd, Fin.val_natAdd]
    omega
  have right (i : Fin a) : Fin.cast (Nat.add_comm a b) (Fin.castAdd b i.rev).rev =
      Fin.natAdd b i := by
    apply Fin.ext
    simp only [Fin.val_cast, Fin.val_rev, Fin.val_castAdd, Fin.val_natAdd]
    omega
  simp only [ordinaryRectangularTensor, Matrix.transpose_apply, Function.comp_apply, left, right]

/-- Reflection of the ordinary contour places the transpose in
the same original edge palette. -/
theorem OrderedTensorLibrary.transpose (L : OrderedTensorLibrary C K)
    {T : Matrix (Fin b → C) (Fin a → C) K} (actual : L.Rectangular T) :
    L.Rectangular Tᵀ := by
  have reflect := L.cast (Nat.add_comm a b) (L.reflect actual)
  have read := funext (ordinaryRectangularTensor_transpose T)
  rw [OrderedTensorLibrary.Rectangular, read]
  exact reflect

/-- Reflection of the ordinary contour places the transpose in
the same original edge palette. -/
theorem IsOrdinaryRectangularValue.transpose {tables : Set (Matrix C C K)}
    {T : Matrix (Fin b → C) (Fin a → C) K} (actual : IsOrdinaryRectangularValue tables T) :
    IsOrdinaryRectangularValue tables Tᵀ :=
  (OrderedTensorLibrary.ordinary tables).transpose actual

/-- For an original torsion-normalized source, the adjoint is a
projective literal graph operator with the exact old edge count. -/
theorem IsOrdinaryRectangularValue.exists_adjoint_hadamard
    {M : Matrix C C K} {T : Matrix (Fin b → C) (Fin a → C) K}
    (actual : IsOrdinaryRectangularValue {M} T)
    (embed : K →+* ℂ) (m : ℂ) (live : m ≠ 0) (H : Matrix C C ℂ)
    {period : ℕ} (large : 2 ≤ period)
    (block : ∀ i j, embed (M i j) = m * H i j) (torsion : ∀ i j, H i j ^ period = 1) :
    ∃ V : Matrix (Fin a → C) (Fin b → C) K, IsOrdinaryRectangularValue {M} V ∧
      ∃ count : ℕ, V.map embed = (m^(period-1) / star m)^count • (T.map embed)ᴴ := by
  obtain ⟨f, fActual, count, read⟩ := exists_ordinaryBoundaryGraphValue_conjugate M embed m
    live H large block torsion actual
  let V := ordinaryRectangularTable f
  have vActual : IsOrdinaryRectangularValue {M} V := ordinaryRectangularValue_of_boundary {M} f fActual
  refine ⟨Vᵀ, vActual.transpose, count, ?_⟩
  ext x y
  change embed (f (operatorContour x y)) = (m^(period-1) / star m)^count * star (embed (T y x))
  rw [read, ordinaryRectangularTensor_contour]

end SymPlGH
