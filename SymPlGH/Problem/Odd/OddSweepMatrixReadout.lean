module

public import SymPlGH.Problem.Odd.OddSweepDiagonal
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Matrix readout of a weighted sweep

The columns of the change-of-basis matrix are orthonormal. When
its entries have the same modulus, the one-step phase readout
multiplies along the sweep and gives the two-step average.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators Matrix ComplexConjugate

variable {S X : Type*} [Fintype S] [DecidableEq S]

/-- Source states are columns, and their destinations are rows. -/
def weightedSweepMatrix (step : S → S) (weight : S → ℂ) : Matrix S S ℂ :=
  fun t s => if t = step s then weight s else 0

/-- Multiplying by a weighted sweep matrix reads the column at the swept index and multiplies by
    its weight. -/
theorem mul_weightedSweepMatrix_apply (Q : Matrix X S ℂ) (step : S → S) (weight : S → ℂ)
    (x : X) (s : S) :
    (Q * weightedSweepMatrix step weight) x s = Q x (step s) * weight s := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (step s)]
  · simp [weightedSweepMatrix]
  · intro t _ different
    simp [weightedSweepMatrix, different]
  · simp

/-- Orthogonal columns and a flat Fourier change of basis turn the
diagonal of the squared transfer into the exact sweep average. -/
theorem square_diagonal_eq_sweepDiagonal [Nonempty S] [Fintype X] [DecidableEq X]
    (T : Matrix X X ℂ) (Q : Matrix X S ℂ)
    (step : S → S) (weight : S → ℂ) (phase : X → S → ℂ)
    (basis : Qᴴ * Q = 1) (flat : ∀ x s, Q x s * conj (Q x s) = (Fintype.card S : ℂ)⁻¹)
    (changeBasis : T = Q * weightedSweepMatrix step weight * Qᴴ)
    (translate : ∀ x s, phase x s =
      (Fintype.card S : ℂ) * (Q x (step s) * conj (Q x s) * weight s)) (x : X) :
    (T ^ 2) x x = sweepDiagonal step (phase x) := by
  let W := weightedSweepMatrix step weight
  have square : T ^ 2 = Q * W * W * Qᴴ := by
    rw [pow_two, changeBasis]
    change (Q * W * Qᴴ) * (Q * W * Qᴴ) = _
    calc
      _ = Q * W * (Qᴴ * Q) * W * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [basis, Matrix.mul_one]
  let count := (Fintype.card S : ℂ)
  have nonzero : count ≠ 0 := by
    change (Fintype.card S : ℂ) ≠ 0
    exact_mod_cast (Fintype.card_pos (α := S)).ne'
  rw [square, Matrix.mul_apply, sweepDiagonal, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  simp only [W, mul_weightedSweepMatrix_apply, Matrix.conjTranspose_apply, Complex.star_def]
  apply (eq_div_iff nonzero).2
  have cancel : count * (Q x (step s) * conj (Q x (step s))) = 1 := by
    rw [flat]
    exact mul_inv_cancel₀ nonzero
  rw [translate x s, translate x (step s)]
  calc
    _ = (count * (Q x (step s) * conj (Q x (step s)))) *
        (Q x (step (step s)) * weight (step s) * weight s * conj (Q x s) * count) := by
      rw [cancel, one_mul]
    _ = _ := by dsimp only [count]; ring

end SymPlGH.TwoSorted
