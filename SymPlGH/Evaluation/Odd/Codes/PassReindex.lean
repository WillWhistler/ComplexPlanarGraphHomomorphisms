module

public import SymPlGH.Evaluation.Odd.Codes.FrameOldPass

/-!
# Passages read on new coordinates of their carriers (Lemma 13.19)

See Lemma 13.19.

The successive passage of two passages read on new coordinates of their carriers is the successive passage read on
the product of the coordinates (`successiveCarrierPassage_reindexCarriers`), and a carrier map commuting with the
blocks of passages commutes, read on new coordinates, with the blocks of the passages read on them
(`block_comm_reindex`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {U X Y X' Y' : Type} [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype X'] [DecidableEq X'] [Fintype Y'] [DecidableEq Y']

/-- **The successive passage of two passages read on new coordinates** is the successive passage read on the product
of the coordinates. -/
theorem successiveCarrierPassage_reindexCarriers (e₁ : X' ≃ X) (e₂ : Y' ≃ Y) (A : Matrix (X × U) (U × X) ℂ)
    (B : Matrix (Y × U) (U × Y) ℂ) :
    successiveCarrierPassage (reindexCarrierPassage e₁ A) (reindexCarrierPassage e₂ B) =
      reindexCarrierPassage (e₁.prodCongr e₂) (successiveCarrierPassage A B) := by
  ext ⟨⟨x, y⟩, u⟩ ⟨u', ⟨x', y'⟩⟩
  simp only [successiveCarrierPassage_apply, reindexCarrierPassage, Matrix.submatrix_apply, Equiv.prodCongr_apply,
    Equiv.coe_refl, Prod.map, id]

/-- **Block commutation read on new coordinates of the carriers.** -/
theorem block_comm_reindex {Z Z' : Type} [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z']
    (eY : Y' ≃ Y) (eZ : Z' ≃ Z) {AY : Matrix (Y × U) (U × Y) ℂ} {AZ : Matrix (Z × U) (U × Z) ℂ}
    {M : Matrix Z Y ℂ} (h : ∀ a c, passageBlock AZ a c * M = M * passageBlock AY a c) (a c : U) :
    passageBlock (reindexCarrierPassage eZ AZ) a c * M.submatrix eZ eY =
      M.submatrix eZ eY * passageBlock (reindexCarrierPassage eY AY) a c := by
  rw [FrameChain.passageBlock_reindexCarrierPassage, FrameChain.passageBlock_reindexCarrierPassage,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h]

end SymPlGH.Evaluation.Odd.Codes
