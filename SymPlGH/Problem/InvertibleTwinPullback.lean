module

public import SymPlGH.Problem.Native.NativePumpSelection
public import Mathlib.Analysis.Matrix.Order

/-!
# Rank and widths of an invertible twin pullback

Surjectivity recovers a principal copy of the quotient. Its
invertible rows identify exactly the original fibres, so the
rank times the common twin width is the number of colours.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix
open scoped BigOperators Classical Matrix

variable {I B : Type*} [Fintype I] [Fintype B]

omit [Fintype I] [Fintype B] in
private theorem recover_twinPullback {K : Type*} (Q : Matrix B B K) (part : I → B)
    (onto : Function.Surjective part) :
    (Q.submatrix part part).submatrix (Function.surjInv onto) (Function.surjInv onto) = Q := by
  ext i j
  exact congrArg₂ Q (Function.rightInverse_surjInv onto i) (Function.rightInverse_surjInv onto j)

/-- A pullback along a surjective numbering has the original rank. -/
theorem rank_twinPullback {K : Type*} [Field K] (Q : Matrix B B K) (part : I → B)
    (onto : Function.Surjective part) :
    (Q.submatrix part part).rank = Q.rank := by
  refine le_antisymm (Matrix.rank_submatrix_le Q part part) ?_
  have lower := Matrix.rank_submatrix_le (Q.submatrix part part) (Function.surjInv onto) (Function.surjInv onto)
  rw [recover_twinPullback Q part onto] at lower
  exact lower

omit [Fintype I] in
/-- In a surjective pullback of an invertible square table, equal
rows identify exactly the fibres of the numbering. -/
theorem twinPullback_sameRow_iff {K : Type*} [Field K] (Q : Matrix B B K)
    (invertible : IsUnit Q) (part : I → B) (onto : Function.Surjective part) (i j : I) :
    Q.submatrix part part i = Q.submatrix part part j ↔ part i = part j := by
  refine ⟨fun equal => ?_, fun same => by ext b; simp only [Matrix.submatrix_apply, same]⟩
  apply (Matrix.linearIndependent_rows_of_isUnit invertible).injective
  funext b
  obtain ⟨a,rfl⟩ := onto b
  exact congrFun equal a

omit [Fintype I] in
/-- The twin quotient of a positive semidefinite pullback is
positive definite if the supplied quotient is invertible. -/
theorem posDef_of_twinPullback_posSemidef
    (Q : Matrix B B ℝ) (invertible : IsUnit Q) (part : I → B) (onto : Function.Surjective part)
    (psd : (Q.submatrix part part).PosSemidef) : Q.PosDef := by
  have psdQ := psd.submatrix (Function.surjInv onto)
  rw [recover_twinPullback Q part onto] at psdQ
  exact psdQ.posDef_iff_isUnit.mpr invertible

omit [Fintype I] in
/-- Every quotient fibre inherits the common cardinality of the
corresponding equal-row class. -/
theorem twinPullback_fibreWidth
    (A : Matrix I I ℝ) (Q : Matrix B B ℝ) (invertible : IsUnit Q) (part : I → B)
    (onto : Function.Surjective part) (pullback : A = Q.submatrix part part)
    (t : ℕ) (width : ∀ i, Nat.card {j // A i = A j} = t) (b : B) :
    Nat.card {j // part j = b} = t := by
  obtain ⟨i,rfl⟩ := onto b
  have fibre : {j // part j = part i} ≃ {j // A i = A j} :=
    Equiv.subtypeEquiv (Equiv.refl I) (fun j => by
      change part j = part i ↔ A i = A j
      rw [pullback, twinPullback_sameRow_iff Q invertible part onto i j]
      exact eq_comm)
  exact (Nat.card_congr fibre).trans (width i)

/-- Each fibre has the common twin width, and there is one
independent row per quotient colour. -/
theorem rank_mul_twinWidth_of_invertiblePullback
    (A : Matrix I I ℝ) (Q : Matrix B B ℝ) (invertible : IsUnit Q) (part : I → B)
    (onto : Function.Surjective part) (pullback : A = Q.submatrix part part)
    (t : ℕ) (width : ∀ i, Nat.card {j // A i = A j} = t) :
    A.rank * t = Fintype.card I := by
  have rank : A.rank = Fintype.card B := by
    rw [pullback, rank_twinPullback Q part onto]
    exact Matrix.rank_of_isUnit Q invertible
  have card := Fintype.card_congr (Equiv.sigmaFiberEquiv part)
  rw [Fintype.card_sigma] at card
  have fibres (b : B) : Fintype.card {i // part i = b} = t :=
    (Nat.card_eq_fintype_card).symm.trans (twinPullback_fibreWidth A Q invertible part onto pullback t width b)
  simp only [fibres, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at card
  exact (congrArg (· * t) rank).trans card

end SymPlGH.TwoSorted
