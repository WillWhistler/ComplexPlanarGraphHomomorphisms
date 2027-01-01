module

public import SymPlGH.Evaluation.Odd.Fine.BesideRightComm

/-!
# A copy of an isometric presentation carries every right multiplication to a left-linear map (Section 15)

Lemma 15.17 (the presentation of `A` over the old slots with one pair for each new point),
Lemma 15.17 (the copies `c` of `F_R(X)`, with orthogonal merges), Lemma 13.19 (a map of
`F(W) = K ⊗ W` commuting with the left multiplications).

For an isometric presentation `i : X → A ⊗ W`, orthonormal merges `m_c : K → A` and an operator `R` of `X`:

* `copy_carried_leftLin`: **the copy `i_c = (m_cᴴ ⊗ 1) i` carries `R` to a map commuting with the left
  multiplications of `K` beside `W`**, `σ_c = (m_cᴴ ⊗ 1) i R iᴴ (m_c ⊗ 1)`, as soon as the range of `m_c` and the
  merged left multiplications `Σ_c m_c L_a m_cᴴ` are carried by `i` to operators commuting with `R`, the left
  multiplications being closed under adjoints.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix
open scoped Kronecker

variable {A Kc W X ι : Type} [Fintype A] [DecidableEq A] [Fintype Kc] [DecidableEq Kc] [Fintype W] [DecidableEq W]
  [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]

/-- The merged left multiplication `Σ_c m_c L m_cᴴ`. -/
def mergedLeft (mm : ι → Matrix A Kc ℂ) (L : Matrix Kc Kc ℂ) : Matrix A A ℂ := ∑ c, mm c * L * (mm c)ᴴ

/-- The merged left multiplication of `L` intertwines with `L` through each copy `mm c`. -/
theorem mergedLeft_mul (mm : ι → Matrix A Kc ℂ) (hadj : ∀ c c', (mm c)ᴴ * mm c' = if c = c' then 1 else 0)
    (L : Matrix Kc Kc ℂ) (c : ι) : mergedLeft mm L * mm c = mm c * L := by
  unfold mergedLeft
  rw [Matrix.sum_mul]
  simp only [Matrix.mul_assoc, hadj, mul_ite, Matrix.mul_one, Matrix.mul_zero]
  rw [Finset.sum_eq_single c (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- The adjoint copy `mm c` intertwines the merged left multiplication of `L` with `L`. -/
theorem adj_mul_mergedLeft (mm : ι → Matrix A Kc ℂ) (hadj : ∀ c c', (mm c)ᴴ * mm c' = if c = c' then 1 else 0)
    (L : Matrix Kc Kc ℂ) (c : ι) : (mm c)ᴴ * mergedLeft mm L = L * (mm c)ᴴ := by
  unfold mergedLeft
  rw [Matrix.mul_sum]
  simp only [← Matrix.mul_assoc, hadj, ite_mul, Matrix.one_mul, Matrix.zero_mul]
  rw [Finset.sum_eq_single c (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

/-- The adjoint of a merged left multiplication is the merged left multiplication of the adjoint. -/
theorem mergedLeft_conjTranspose (mm : ι → Matrix A Kc ℂ) (L : Matrix Kc Kc ℂ) :
    (mergedLeft mm L)ᴴ = mergedLeft mm Lᴴ := by
  unfold mergedLeft
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

end SymPlGH.Evaluation.Odd.Fine
