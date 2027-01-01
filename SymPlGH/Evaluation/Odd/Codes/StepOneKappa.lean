module

public import SymPlGH.Evaluation.Odd.Codes.StepOneRight

/-!
# The step merge beside a code commutes with the right multiplications (Lemmas 15.17 and 13.19)

See Lemmas 15.17 and 13.19.

For a carrier `C_H` mapped naturally by `λ` into the pair carrier beside a carrier `C_W` (the isometry of a code into
its pair and its word), `κ_x = (stepOne_xᴴ ⊗ 1)(1 ⊗ λ)` merges the pair of the code at the position pair `x`:

* `stepKappa_openedRight`: **`κ_x` carries the right action on `K ⊗ H` to the right action on `K ⊗ W`**;
* `stepKappa_comm_frobRight`: **conjugated by the passages, `c_W κ_x c_Hᴴ` commutes with the right
  multiplications** `1 ⊗ R_b` of the reference.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

variable (F : CodeFamily Bool) (O : OuterOpening F) {H W : Type} [Fintype H] [DecidableEq H] [Fintype W]
  [DecidableEq W] (CH : F.Carrier H) (CW : F.Carrier W) (lam : Matrix ((F.X false × F.X true) × W) H ℂ)

/-- **The step merge beside a natural map into the pair and a carrier carries the right actions.** -/
theorem stepKappa_openedRight (hlam : CodeFamily.Carrier.Hom CH ((FrameChain.pairCarrier F).tensor CW) lam)
    (x : PositionPair F O) (T : Matrix (Fin O.k) (Fin O.k) ℂ) :
    ((stepOne F O x)ᴴ ⊗ₖ (1 : Matrix W W ℂ)).submatrix id (Equiv.prodAssoc (Fin O.k) _ W).symm *
        ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ lam) *
        openedRight (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass CH O.sort O.res.ι) T =
      openedRight (F.compMulOf O.sort O.res.ι) O.res.unitCol (F.compPass CW O.sort O.res.ι) T *
        (((stepOne F O x)ᴴ ⊗ₖ (1 : Matrix W W ℂ)).submatrix id (Equiv.prodAssoc (Fin O.k) _ W).symm *
          ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ lam)) := by
  have hT : F.compPass ((FrameChain.pairCarrier F).tensor CW) O.sort O.res.ι =
      successiveCarrierPassage (F.compPass (FrameChain.pairCarrier F) O.sort O.res.ι)
        (F.compPass CW O.sort O.res.ι) := CodeFamily.compPass_tensor O.res _ _
  have hblk : ∀ l' l, passageBlock (successiveCarrierPassage (F.compPass (FrameChain.pairCarrier F) O.sort O.res.ι)
      (F.compPass CW O.sort O.res.ι)) l' l * lam = lam * passageBlock (F.compPass CH O.sort O.res.ι) l' l := by
    intro l' l
    rw [← hT]
    exact CodeFamily.Carrier.Hom.compPass O.res hlam l' l
  have huPW := (O.res.compPass_unitary' ((FrameChain.pairCarrier F).tensor CW)).1
  rw [hT] at huPW
  have uW := O.res.compPass_unitary' CW
  exact merge_kappa_openedRight O.res.specialDaggerFrobenius _ _ _ _ (stepOne_adjoint_openedRight F O x)
    (openedRight_leftLin O.res.specialDaggerFrobenius _ uW.1 uW.2 (O.res.compPass_mul' CW)) lam hblk
    (O.res.compPass_unitary' CH).2 huPW T

/-- **Conjugated by the passages, the step merge beside a natural map commutes with the right multiplications.** -/
theorem stepKappa_comm_frobRight (hlam : CodeFamily.Carrier.Hom CH ((FrameChain.pairCarrier F).tensor CW) lam)
    (x : PositionPair F O) (b : Matrix (Fin O.k) Unit ℂ) :
    F.compPass CW O.sort O.res.ι *
        (((stepOne F O x)ᴴ ⊗ₖ (1 : Matrix W W ℂ)).submatrix id (Equiv.prodAssoc (Fin O.k) _ W).symm *
          ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ lam)) * (F.compPass CH O.sort O.res.ι)ᴴ *
        ((1 : Matrix H H ℂ) ⊗ₖ frobRight (F.compMulOf O.sort O.res.ι) b) =
      ((1 : Matrix W W ℂ) ⊗ₖ frobRight (F.compMulOf O.sort O.res.ι) b) *
        (F.compPass CW O.sort O.res.ι *
          (((stepOne F O x)ᴴ ⊗ₖ (1 : Matrix W W ℂ)).submatrix id (Equiv.prodAssoc (Fin O.k) _ W).symm *
            ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ lam)) * (F.compPass CH O.sort O.res.ι)ᴴ) :=
  kappa_comm_frobRight O.res.specialDaggerFrobenius _ _ _ (stepKappa_openedRight F O CH CW lam hlam x)
    (O.res.compPass_unitary' CW).2 (O.res.compPass_unitary' CH).2 b

end SymPlGH.Evaluation.Odd.Codes
