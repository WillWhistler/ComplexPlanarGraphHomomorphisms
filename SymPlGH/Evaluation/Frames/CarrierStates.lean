module

public import SymPlGH.Evaluation.Frames.CarrierRightUnit

/-!
# States of carriers passed literally, and their transport (Lemma 13.19 and Section 15)

Lemma 13.19 (opened points) and Lemma 15.16 (both outer codes pass `w` literally, so `w` is natural for the
passages of `K`; `D_w : E_0 -> Y` is the neutral action on `w`).

A state `v : ℂ → Y` of a carrier is passed literally by the codes when every block of every code passage
acts on it as the Kronecker delta of its labels. This is the naturality of `v` from the unit carrier
(`Carrier.hom_state_iff`). A natural map with a two-sided scalar inverse carries a literal state back to a
literal state (`Carrier.literal_of_hom`), and the action on a literal state `w` through a natural product
`μ : P ⊗ Q → Q` is natural (`Carrier.hom_action`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily.Carrier

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- A state passed literally by every block of every code passage. -/
def Literal (P : F.Carrier Y) (v : Matrix Y Unit ℂ) : Prop :=
  ∀ s a b, passageBlock (P.pass s) a b * v = if a = b then v else 0

/-- Scalar multiples of literal states are literal. -/
theorem Literal.smul {P : F.Carrier Y} {v : Matrix Y Unit ℂ} (c : ℂ) (h : Literal P v) :
    Literal P (c • v) := fun s a b => by
  rw [Matrix.mul_smul, h s a b]
  split_ifs <;> simp

/-- **A state is natural from the unit carrier exactly when it is passed literally.** -/
theorem hom_state_iff (P : F.Carrier Y) (v : Matrix Y Unit ℂ) :
    Hom (unitC F) P v ↔ Literal P v := by
  constructor
  · intro h s a b
    rw [h s a b, unitC_block]
    split_ifs <;> simp
  · intro h s a b
    rw [h s a b, unitC_block]
    split_ifs <;> simp

/-- **A natural map with a two-sided scalar inverse reflects literal states.** -/
theorem literal_of_hom {P : F.Carrier Y} {Q : F.Carrier Z} {M : Matrix Z Y ℂ} (h : Hom P Q M)
    (M' : Matrix Y Z ℂ) (c : ℂ) (hc : c ≠ 0) (left : M' * M = c • 1) (right : M * M' = c • 1)
    {v : Matrix Y Unit ℂ} (hv : Literal Q (M * v)) : Literal P v := by
  have h' := h.inverse M' c hc left right
  intro s a b
  have e : v = c⁻¹ • (M' * (M * v)) := by
    rw [← Matrix.mul_assoc, left, Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hc,
      one_smul]
  calc passageBlock (P.pass s) a b * v
      = c⁻¹ • (M' * (passageBlock (Q.pass s) a b * (M * v))) := by
        conv_lhs => rw [e]
        rw [Matrix.mul_smul, ← Matrix.mul_assoc, h' s a b, Matrix.mul_assoc]
    _ = _ := by
        rw [hv s a b]
        split_ifs
        · exact e.symm
        · simp

/-- **The action on a literal state through a natural product is natural**: `x ↦ μ(x ⊗ w)`. -/
theorem hom_action {P : F.Carrier X} {Q : F.Carrier Y} {μ : Matrix Y (X × Y) ℂ}
    (hμ : Hom (P.tensor Q) Q μ) {w : Matrix Y Unit ℂ} (hw : Literal Q w) :
    Hom P Q (μ * (((1 : Matrix X X ℂ) ⊗ₖ w) * (rightUnitorMat X)ᴴ)) :=
  ((hom_rightUnitor P).adjoint.comp ((Hom.id P).kron ((hom_state_iff Q w).mpr hw))).comp hμ

end SymPlGH.Evaluation.Frames.CodeFamily.Carrier
