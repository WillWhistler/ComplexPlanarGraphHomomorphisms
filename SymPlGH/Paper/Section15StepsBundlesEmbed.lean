module

public import SymPlGH.Paper.Section15StepsBundlesLegs

/-!
# Section 15.11, group D10: the embedding of the lift beside the further lists

Proof of Lemma 15.56, (v): over `𝒩' = 𝒩 ⊗ ℛ` the lift of `X` at a place of `𝒩` is the lift over `𝒩` beside `ℛ`.
The comparison is the isometry `J` of `X ⊗ H ⊗ M ⊗ ℛ` into `X ⊗ H' ⊗ M'` (`longEmbed`): the further list splits by the
coproduct of `ℛ`; one branch passes back through `X ⊗ M` (a passage `qXM`, for an object of grade zero the
compression of the letterwise passage, unitary) to sit beside `H`, the other stays beside `M`; `Γ` carries
both legs back to the legs over `𝒩'`.

* `longEmbedEquivIn`, `longEmbedEquivOut`: the coordinates of the passage of the first branch.
* `longEmbed`, `longEmbed_isometry`: `J` and `J^* J = 1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
  SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Embedding

variable (F : CodeFamily Bool) {P : ℕ} (t : Fin P → Bool)
  {Xo Hh Mm Hh' Mm' : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Hh] [DecidableEq Hh] [Fintype Mm] [DecidableEq Mm]
  [Fintype Hh'] [DecidableEq Hh'] [Fintype Mm'] [DecidableEq Mm']

/-- The coordinates in which the passage of the second branch acts. -/
def longEmbedEquivIn (Xo Hh Mm R : Type) : (Xo × (Hh × Mm)) × (R × R) ≃ Hh × (((Xo × Mm) × R) × R) where
  toFun p := (p.1.2.1, (((p.1.1, p.1.2.2), p.2.1), p.2.2))
  invFun p := ((p.2.1.1.1, (p.1, p.2.1.1.2)), (p.2.1.2, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The coordinates after the passage, the branch beside `H`. -/
def longEmbedEquivOut (Xo Hh Mm R : Type) : Xo × ((Hh × R) × (Mm × R)) ≃ Hh × ((R × (Xo × Mm)) × R) where
  toFun p := (p.2.1.1, ((p.2.1.2, (p.1, p.2.2.1)), p.2.2.2))
  invFun p := (p.2.1.2.1, ((p.1, p.2.1.1), (p.2.1.2.2, p.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The embedding of `X^♮ ⊗ ℛ` into the space of the lift over the longer lists** (proof of Lemma 15.56, (v)): the
further list splits by the coproduct of `ℛ`, the first branch passes back through `X ⊗ M` (by `qXM`, the passage of
`X ⊗ M` through the further lists) to sit beside `H`, and `Γ` carries both legs back. -/
def longEmbed (qXM : Matrix (F.Tup t × (Xo × Mm)) ((Xo × Mm) × F.Tup t) ℂ) (Γh : Matrix (Hh × F.Tup t) Hh' ℂ) (Γm : Matrix (Mm × F.Tup t) Mm' ℂ) :
    Matrix (Xo × (Hh' × Mm')) ((Xo × (Hh × Mm)) × F.Tup t) ℂ :=
  ((1 : Matrix Xo Xo ℂ) ⊗ₖ (Γhᴴ ⊗ₖ Γmᴴ)) *
    (((1 : Matrix Hh Hh ℂ) ⊗ₖ (qXM ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ))).submatrix
      (longEmbedEquivOut Xo Hh Mm (F.Tup t)) (longEmbedEquivIn Xo Hh Mm (F.Tup t))) *
    ((1 : Matrix (Xo × (Hh × Mm)) (Xo × (Hh × Mm)) ℂ) ⊗ₖ (F.frameMul t)ᴴ)

/-- **The embedding is an isometry**: `Γ` is unitary, the passage is an isometry and `ℛ` is special. -/
theorem longEmbed_isometry (qXM : Matrix (F.Tup t × (Xo × Mm)) ((Xo × Mm) × F.Tup t) ℂ)
    (Γh : Matrix (Hh × F.Tup t) Hh' ℂ) (Γm : Matrix (Mm × F.Tup t) Mm' ℂ) (hq : qXMᴴ * qXM = 1)
    (hh : Γh * Γhᴴ = 1) (hm : Γm * Γmᴴ = 1) :
    (longEmbed F t qXM Γh Γm)ᴴ * longEmbed F t qXM Γh Γm = 1 := by
  have hs := listMul_coisometry F t
  have hA : ((1 : Matrix Xo Xo ℂ) ⊗ₖ (Γhᴴ ⊗ₖ Γmᴴ))ᴴ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (Γhᴴ ⊗ₖ Γmᴴ)) = 1 := by
    simp only [conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose, ← mul_kronecker_mul,
      Matrix.one_mul, hh, hm, one_kronecker_one]
  have hB : ((((1 : Matrix Hh Hh ℂ) ⊗ₖ (qXM ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ))).submatrix
      (longEmbedEquivOut Xo Hh Mm (F.Tup t)) (longEmbedEquivIn Xo Hh Mm (F.Tup t))))ᴴ *
      (((1 : Matrix Hh Hh ℂ) ⊗ₖ (qXM ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ))).submatrix
      (longEmbedEquivOut Xo Hh Mm (F.Tup t)) (longEmbedEquivIn Xo Hh Mm (F.Tup t))) = 1 := by
    rw [conjTranspose_submatrix, submatrix_mul_equiv]
    simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      Matrix.one_mul, hq, one_kronecker_one, submatrix_one_equiv]
  have hC : ((1 : Matrix (Xo × (Hh × Mm)) (Xo × (Hh × Mm)) ℂ) ⊗ₖ (F.frameMul t)ᴴ)ᴴ *
      ((1 : Matrix (Xo × (Hh × Mm)) (Xo × (Hh × Mm)) ℂ) ⊗ₖ (F.frameMul t)ᴴ) = 1 := by
    simp only [conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose, ← mul_kronecker_mul,
      Matrix.one_mul, hs, one_kronecker_one]
  unfold longEmbed
  set A := (1 : Matrix Xo Xo ℂ) ⊗ₖ (Γhᴴ ⊗ₖ Γmᴴ)
  set B := ((1 : Matrix Hh Hh ℂ) ⊗ₖ (qXM ⊗ₖ (1 : Matrix (F.Tup t) (F.Tup t) ℂ))).submatrix
      (longEmbedEquivOut Xo Hh Mm (F.Tup t)) (longEmbedEquivIn Xo Hh Mm (F.Tup t))
  set C := (1 : Matrix (Xo × (Hh × Mm)) (Xo × (Hh × Mm)) ℂ) ⊗ₖ (F.frameMul t)ᴴ
  calc (A * B * C)ᴴ * (A * B * C) = Cᴴ * (Bᴴ * (Aᴴ * A) * B) * C := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hA, Matrix.mul_one, hB, Matrix.mul_one, hC]

end Embedding

end SymPlGH.Paper.Section15Steps
