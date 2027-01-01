module

public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import SymPlGH.Core.Matrix.MatrixCablePassage

@[expose] public section

attribute [local simp] Function.swap

/-!
# Blocks of dual passages and the exchange of the two letters of a chart (Lemma 15.17)

Lemma 15.17 (one position at both ends of a letter), Lemma 15.17 (the `*`-law of the chart).

For the passages `c_W`, `c_V` of the pins through two letters whose cap `W V → 𝟙` passes the pins literally, the
blocks satisfy `Σ_m (B^W_(m t))ᵀ B^V_(t m) = 1` at every pin `t`; with the checkerboard laws this forces
`(B^W_(m t))ᵀ = B^V_(t m)` (`passageBlock_transpose_of_cap`). A matrix `v` of the pair of letters fixed by the
blocks at `t`, `P_t v Q_tᵀ = v`, is then fixed by the whole block of the pair at `t`, and so is `vᴴ`, the matrix with
the two letters exchanged and conjugated (`sum_blocks_conjTranspose`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition

variable {n X : Type} [Fintype n] [DecidableEq n] [Fintype X] [DecidableEq X]

/-- **Dual blocks are transposes**: if `Σ_m (B^W_(m t))ᵀ B^V_(t m) = 1` for checkerboard passages, then
`(B^W_(k t))ᵀ = B^V_(t k)` for every `k`. -/
theorem passageBlock_transpose_of_cap {cW cV : Matrix (n × X) (X × n) ℂ} (hW : CheckerboardBlockProjections cW)
    (hV : CheckerboardBlockProjections cV) (t : X)
    (hcap : ∑ m, (passageBlock cW m t)ᵀ * passageBlock cV t m = 1) (k : X) :
    (passageBlock cW k t)ᵀ = passageBlock cV t k := by
  have h1 : (passageBlock cW k t)ᵀ = (passageBlock cW k t)ᵀ * passageBlock cV t k := by
    conv_lhs => rw [← Matrix.mul_one (passageBlock cW k t)ᵀ, ← hcap]
    rw [Matrix.mul_sum, Finset.sum_eq_single k]
    · rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, hW.columnProduct t k k]; simp
    · intro m _ hm
      rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, hW.columnProduct t m k]; simp [hm]
    · simp
  have h2 : passageBlock cV t k = (passageBlock cW k t)ᵀ * passageBlock cV t k := by
    conv_lhs => rw [← Matrix.one_mul (passageBlock cV t k), ← hcap]
    rw [Matrix.sum_mul, Finset.sum_eq_single k]
    · rw [Matrix.mul_assoc, hV.rowProduct t k k]; simp
    · intro m _ hm
      rw [Matrix.mul_assoc, hV.rowProduct t m k]; simp [hm]
    · simp
  exact h1.trans h2.symm

variable {ι : Type} [Fintype ι]

/-- **The pin cut of a magic passage is its block**: `Σ_z conj c(z, m | p, a) c(z, m | p, b) = B_(m p)(a, b)`. -/
theorem sum_star_pass_mul {c : Matrix (n × X) (X × n) ℂ} (hc : CheckerboardBlockProjections c) (m p : X) (a b : n) :
    ∑ z, star (c (z, m) (p, a)) * c (z, m) (p, b) = passageBlock c m p a b := by
  have h := congrFun (congrFun (hc.rowProduct m p p) a) b
  simp only [ite_true] at h
  rw [← h, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hh := congrFun (congrFun (hc.hermitian m p).eq a) z
  simp only [Matrix.conjTranspose_apply, passageBlock] at hh ⊢
  rw [hh]

omit [DecidableEq n] in
/-- The entries of `Σ_s P_s V Q_sᵀ`. -/
theorem sum_blocks_apply {ι : Type} [Fintype ι] (P Q : ι → Matrix n n ℂ) (V : Matrix n n ℂ) (z₁ z₂ : n) :
    (∑ s, P s * V * (Q s)ᵀ) z₁ z₂ = ∑ y₁, ∑ y₂, (∑ s, P s z₁ y₁ * Q s z₂ y₂) * V y₁ y₂ := by
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring

end SymPlGH.Evaluation.Odd.Codes
