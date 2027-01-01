module

public import SymPlGH.Paper.Section15PiecesGramIntertwine

/-!
# The matrix and Gram operator of a linear chart

Read the values of the chart as vectors indexed by pairs. Entries of the Gram
operator are traces of products of chart values. A nonzero scalar action of the
Gram operator on the chart domain implies injectivity there.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Matrix

variable {D K : Type} [DecidableEq D]

/-- The columns are the values of the chart on the coordinate vectors. -/
def chartLinMatrix (f : (D → ℂ) →ₗ[ℂ] Matrix K K ℂ) : Matrix (K × K) D ℂ :=
  Matrix.of fun p q => f (Pi.single q 1) p.1 p.2

/-- Reading the coordinate pairs of the matrix product gives the chart value. -/
theorem chartLinMatrix_apply [Fintype D] (f : (D → ℂ) →ₗ[ℂ] Matrix K K ℂ) (a : D → ℂ) :
    readChartMatrix (chartLinMatrix f *ᵥ a) = f a := by
  have ha : (∑ i, a i • (Pi.single i 1 : D → ℂ)) = a := by
    funext i
    simp [Pi.single_apply]
  have h := congrArg f ha
  rw [map_sum] at h
  ext i j
  rw [← h]
  simp only [readChartMatrix, Matrix.of_apply, Matrix.mulVec, dotProduct, chartLinMatrix,
    Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The entries of the Gram matrix are Hilbert–Schmidt pairings of chart columns. -/
theorem chartLinMatrix_gram [Fintype K] (f : (D → ℂ) →ₗ[ℂ] Matrix K K ℂ) (i j : D) :
    ((chartLinMatrix f)ᴴ * chartLinMatrix f) i j =
      ((f (Pi.single i 1))ᴴ * f (Pi.single j 1)).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, chartLinMatrix, Matrix.of_apply]
  exact Finset.sum_comm

variable [Fintype D] [Fintype K]

/-- A nonzero scalar multiple of an operator fixing the domain suffices for injectivity. -/
theorem chart_inj_on_gram_smul (f : (D → ℂ) →ₗ[ℂ] Matrix K K ℂ) (S : Submodule ℂ (D → ℂ))
    (P : Matrix D D ℂ) (c : ℂ) (hc : c ≠ 0)
    (hgram : (chartLinMatrix f)ᴴ * chartLinMatrix f = c • P) (hfix : ∀ a ∈ S, P *ᵥ a = a) :
    Function.Injective (f.domRestrict S) := by
  intro x y h
  change f x = f y at h
  rw [← chartLinMatrix_apply, ← chartLinMatrix_apply] at h
  have e : chartLinMatrix f *ᵥ (x : D → ℂ) = chartLinMatrix f *ᵥ (y : D → ℂ) := by
    funext ⟨i,j⟩
    exact congrFun (congrFun h i) j
  have g := congrArg ((chartLinMatrix f)ᴴ *ᵥ ·) e
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hgram, Matrix.smul_mulVec, Matrix.smul_mulVec,
    hfix _ x.2, hfix _ y.2] at g
  exact Subtype.ext (smul_right_injective _ hc g)

/-- The chart is injective on every submodule fixed by its Gram operator. -/
theorem chart_inj_on_gram (f : (D → ℂ) →ₗ[ℂ] Matrix K K ℂ) (S : Submodule ℂ (D → ℂ))
    (P : Matrix D D ℂ) (hgram : (chartLinMatrix f)ᴴ * chartLinMatrix f = P)
    (hfix : ∀ a ∈ S, P *ᵥ a = a) : Function.Injective (f.domRestrict S) :=
  chart_inj_on_gram_smul f S P 1 one_ne_zero (by rw [one_smul, hgram]) hfix

end SymPlGH.Paper.Section15Steps
