module

public import SymPlGH.Evaluation.Frames.CarrierStates

/-!
# The pointwise action of a literal state (Lemma 15.16)

See Lemma 15.16.

For a carrier `Q` with coordinate COPY product natural from `P ⊗ Q` (the pointwise product of functions)
and a literal state `w` of `Q`, the map `x ↦ μ(x ⊗ w)` is the diagonal matrix of `w`
(`copyAction_eq_diagonal`), and it is natural (`Carrier.hom_action`). So the diagonal `D_w` is a natural map.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily.Carrier

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {X : Type} [Fintype X] [DecidableEq X]

/-- **The pointwise action of a state is its diagonal.** -/
theorem copyAction_eq_diagonal (w : Matrix X Unit ℂ) :
    (coordinateCopy (C := X))ᴴ * (((1 : Matrix X X ℂ) ⊗ₖ w) * (rightUnitorMat X)ᴴ) =
      Matrix.diagonal fun a => w a () := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (a, a)]
  · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b, Finset.sum_eq_single ()]
    · by_cases e : a = b
      · subst e; simp [coordinateCopy, rightUnitorMat, kroneckerMap_apply]
      · simp [coordinateCopy, rightUnitorMat, kroneckerMap_apply, e]
    · intro u _ hu; exact absurd (Subsingleton.elim u ()) hu
    · simp
    · intro c _ hc; simp [rightUnitorMat, hc]
    · simp
  · intro p _ hp
    simp only [conjTranspose_apply, coordinateCopy]
    rw [ite_eq_right_iff.mpr (fun h => absurd h hp), star_zero, zero_mul]
  · simp

/-- **The diagonal of a literal state is natural.** -/
theorem hom_diagonal {P Q : F.Carrier X}
    (hμ : Hom (P.tensor Q) Q (coordinateCopy (C := X))ᴴ) {w : Matrix X Unit ℂ} (hw : Literal Q w) :
    Hom P Q (Matrix.diagonal fun a => w a ()) := by
  rw [← copyAction_eq_diagonal]
  exact hom_action hμ hw

end SymPlGH.Evaluation.Frames.CodeFamily.Carrier
