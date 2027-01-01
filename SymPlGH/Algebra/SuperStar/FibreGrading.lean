module

public import SymPlGH.Algebra.SuperStar.InvolutionGrading

/-!
# Involutive automorphisms of a family of matrix blocks are diagonal gradings fibre by fibre

Lemma 15.17 (the graded-simple blocks of the vacuum and its two actions),
Section 15: the parity of the host, read in the reduced blocks of the chart.

A family of linear maps `U α β` of the rectangular matrices `Matrix (F α) (F β) ℂ`, multiplicative for
the products of blocks, unital, involutive and Hilbert–Schmidt unitary (`FibreInvolution`), is the
conjugation `X ↦ γ_α X γ_β` by gradings `γ_α = W_α Γ_α W_αᴴ` of the fibres, with `W_α` unitary and
`Γ_α = gradingOp par_α` (`FibreInvolution.exists_grading`):

* on a diagonal block, `U α α` is an involutive automorphism of a full matrix algebra, hence a
  conjugation by a self-adjoint involution `g_α` in adapted coordinates
  (`exists_unitary_gradingOp_of_involution`);
* off the diagonal, `X ↦ g_α (U α β X) g_β` commutes with the left and right multiplications, so it
  is a scalar `λ_αβ` (`schur_rect`), a sign by the involution, multiplicative along the blocks;
* the signs are `λ_αβ = s_α s_β` for signs `s_α`, absorbed by reversing the parities of the fibres
  with `s_α = -1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Algebra.Super

open Matrix
open scoped BigOperators ComplexOrder

section Schur

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **A bimodule endomorphism of the rectangular matrices is a scalar.** -/
theorem schur_rect (Φ : Matrix m n ℂ →ₗ[ℂ] Matrix m n ℂ) (hl : ∀ A X, Φ (A * X) = A * Φ X)
    (hr : ∀ X B, Φ (X * B) = Φ X * B) : ∃ c : ℂ, ∀ X, Φ X = c • X := by
  cases isEmpty_or_nonempty m
  · exact ⟨0, fun X => Subsingleton.elim _ _⟩
  cases isEmpty_or_nonempty n
  · exact ⟨0, fun X => Subsingleton.elim _ _⟩
  obtain ⟨a₀⟩ := ‹Nonempty m›
  obtain ⟨b₀⟩ := ‹Nonempty n›
  refine ⟨Φ (single a₀ b₀ 1) a₀ b₀, fun X => ?_⟩
  have unit : ∀ a b, Φ (single a b 1) = Φ (single a₀ b₀ 1) a₀ b₀ • single a b (1 : ℂ) := by
    intro a b
    have e : single a b (1 : ℂ) = single a a₀ (1 : ℂ) * single a₀ b₀ (1 : ℂ) * single b₀ b (1 : ℂ) := by
      rw [single_mul_single_same, single_mul_single_same]; simp
    have key : Φ (single a b (1 : ℂ)) =
        single a a₀ (1 : ℂ) * Φ (single a₀ b₀ (1 : ℂ)) * single b₀ b (1 : ℂ) := by
      conv_lhs => rw [e]
      rw [hr, hl]
    rw [key, single_mul_mul_single, one_mul, mul_one, smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [matrix_eq_sum_single X]
  conv_rhs => rw [matrix_eq_sum_single X]
  simp only [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have e : single a b (X a b) = X a b • single a b (1 : ℂ) := by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [e, map_smul, unit, smul_smul, smul_smul, mul_comm]

end Schur

section Fibres

variable {P : Type} [Fintype P] [DecidableEq P] (F : P → Type) [∀ α, Fintype (F α)]
  [∀ α, DecidableEq (F α)]

/-- **An involutive Hilbert–Schmidt-unitary automorphism of a family of matrix blocks.** -/
structure FibreInvolution (U : ∀ α β, Matrix (F α) (F β) ℂ →ₗ[ℂ] Matrix (F α) (F β) ℂ) : Prop where
  map_mul : ∀ α γ β (X : Matrix (F α) (F γ) ℂ) (Y : Matrix (F γ) (F β) ℂ),
    U α β (X * Y) = U α γ X * U γ β Y
  map_one : ∀ α, U α α 1 = 1
  invol : ∀ α β X, U α β (U α β X) = X
  inner : ∀ α β (X Y : Matrix (F α) (F β) ℂ), ((U α β X)ᴴ * U α β Y).trace = (Xᴴ * Y).trace

variable {F}

namespace FibreInvolution

variable {U : ∀ α β, Matrix (F α) (F β) ℂ →ₗ[ℂ] Matrix (F α) (F β) ℂ} (h : FibreInvolution F U)
include h

/-- The diagonal block `U α α` of the automorphism is an involutive automorphism of the full matrix
    algebra on the fibre over `α`. -/
theorem diag (α : P) : InvolutionData (U α α) where
  map_mul X Y := h.map_mul α α α X Y
  map_one := h.map_one α
  invol := h.invol α α
  inner := h.inner α α

/-- The grading of a fibre: a self-adjoint unitary involution implementing the diagonal block. -/
theorem exists_diag_grading (α : P) :
    ∃ W : Matrix (F α) (F α) ℂ, W ∈ unitaryGroup (F α) ℂ ∧ ∃ par : F α → ZMod 2,
      ∀ X, U α α X = W * gradingOp par * Wᴴ * X * (W * gradingOp par * Wᴴ) :=
  exists_unitary_gradingOp_of_involution (h.diag α)

/-- Chosen adapted coordinates of a fibre. -/
def W (α : P) : Matrix (F α) (F α) ℂ := Classical.choose (h.exists_diag_grading α)

/-- Each fibre operator `W α` is unitary. -/
theorem W_mem (α : P) : h.W α ∈ unitaryGroup (F α) ℂ := (Classical.choose_spec (h.exists_diag_grading α)).1

/-- Chosen parities of a fibre. -/
def par₀ (α : P) : F α → ZMod 2 := Classical.choose (Classical.choose_spec (h.exists_diag_grading α)).2

/-- The grading `g_α = W Γ Wᴴ` of a fibre. -/
def g (α : P) : Matrix (F α) (F α) ℂ := h.W α * gradingOp (h.par₀ α) * (h.W α)ᴴ

/-- On the diagonal block over `α`, the automorphism is conjugation by the grading `g α`. -/
theorem diag_eq (α : P) (X : Matrix (F α) (F α) ℂ) : U α α X = h.g α * X * h.g α :=
  Classical.choose_spec (Classical.choose_spec (h.exists_diag_grading α)).2 X

/-- The grading on each fibre squares to the identity. -/
theorem g_sq (α : P) : h.g α * h.g α = 1 := by
  have hW : (h.W α)ᴴ * h.W α = 1 := by
    rw [← star_eq_conjTranspose]; exact (mem_unitaryGroup_iff').mp (h.W_mem α)
  have hW' : h.W α * (h.W α)ᴴ = 1 := by
    rw [← star_eq_conjTranspose]; exact (mem_unitaryGroup_iff).mp (h.W_mem α)
  unfold g
  calc h.W α * gradingOp (h.par₀ α) * (h.W α)ᴴ * (h.W α * gradingOp (h.par₀ α) * (h.W α)ᴴ)
      = h.W α * (gradingOp (h.par₀ α) * ((h.W α)ᴴ * h.W α) * gradingOp (h.par₀ α)) * (h.W α)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by simp only [hW, Matrix.mul_one, gradingOp_mul_self, hW']

/-- `U` on a block, twisted by the gradings: a bimodule map. -/
def twist (α β : P) : Matrix (F α) (F β) ℂ →ₗ[ℂ] Matrix (F α) (F β) ℂ where
  toFun X := h.g α * U α β X * h.g β
  map_add' X Y := by rw [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- The fibre twist of a block `X` is `g α * U α β X * g β`, conjugation by the grading operators
    of the fibres. -/
theorem twist_apply (α β : P) (X : Matrix (F α) (F β) ℂ) :
    h.twist α β X = h.g α * U α β X * h.g β := rfl

/-- The twist between two fibres acts as a scalar. -/
theorem exists_twist_scalar (α β : P) : ∃ c : ℂ, ∀ X, h.twist α β X = c • X := by
  apply schur_rect
  · intro A X
    rw [twist_apply, twist_apply, h.map_mul α α β, h.diag_eq]
    calc h.g α * (h.g α * A * h.g α * U α β X) * h.g β
        = (h.g α * h.g α) * A * (h.g α * U α β X * h.g β) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h.g_sq, Matrix.one_mul]
  · intro X B
    rw [twist_apply, twist_apply, h.map_mul α β β, h.diag_eq]
    calc h.g α * (U α β X * (h.g β * B * h.g β)) * h.g β
        = h.g α * U α β X * h.g β * B * (h.g β * h.g β) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h.g_sq, Matrix.mul_one]

/-- The scalar of a block. -/
def lam (α β : P) : ℂ := Classical.choose (h.exists_twist_scalar α β)

/-- On the off-diagonal blocks, the twist is multiplication by the scalar `lam α β`. -/
theorem twist_eq (α β : P) (X : Matrix (F α) (F β) ℂ) : h.twist α β X = h.lam α β • X :=
  Classical.choose_spec (h.exists_twist_scalar α β) X

/-- **`U` on a block is the conjugation by the gradings, up to the scalar of the block.** -/
theorem block_eq (α β : P) (X : Matrix (F α) (F β) ℂ) :
    U α β X = h.lam α β • (h.g α * X * h.g β) := by
  have e := h.twist_eq α β X
  rw [twist_apply] at e
  calc U α β X = (h.g α * h.g α) * U α β X * (h.g β * h.g β) := by
        rw [h.g_sq, h.g_sq, Matrix.one_mul, Matrix.mul_one]
    _ = h.g α * (h.g α * U α β X * h.g β) * h.g β := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [e, Matrix.mul_smul, Matrix.smul_mul]

end FibreInvolution

end Fibres

end SymPlGH.Algebra.Super
