module

public import SymPlGH.Evaluation.Odd.Fine.OpenedTensor
public import SymPlGH.Evaluation.Odd.Fine.UnitLetter

/-!
# The opening of a tensor carrier on a slot resolution Lemma 13.19, Lemmas 13.19 and 13.25

Lemma 13.19 (crossings extend to words by cabling),
Lemma 13.25 (the tensor rule), and the proof of Lemma 15.16.

On a slot resolution the compressed passage through `P ⊗ Q` is the successive compressed passage
(`compPass_tensor`), so the opened carrier of `P ⊗ Q` at a passing component is the opened tensor
carrier of the two openings (`carrierTensorData_eq`), and
`carrierTensorIso : F(P) ⊗ F(Q) ≅ F(P ⊗ Q)` in `BimCat` (`OpenedCarrierData.tensorIso`). The
opened letter of a carrier with a natural product and unit has the opened carrier as its
bimodule (`unitLetterData_letter`), so for `End(V) = V ⊗ Vᵛ` the letter `E` is the balanced
product of the openings of `V` and `Vᵛ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z]
  [DecidableEq Z] (P : F.Carrier Y) (Q : F.Carrier Z)
  {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ} (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)

/-- **The opened carrier of `P ⊗ Q`** as the opened tensor carrier of the openings of `P` and `Q`. -/
def carrierTensorData
    (passP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass P sort R.ι) (V * Vᴴ))
    (passQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass Q sort R.ι) (V * Vᴴ))
    (passPQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (P.tensor Q) sort R.ι)
      (V * Vᴴ)) :
    OpenedCarrierData R.specialDaggerFrobenius R.unitValue_eq_leftTrace hV hp :=
  (carrierData R P hV hp passP).tensor (carrierData R Q hV hp passQ) (F.compPass (P.tensor Q) sort R.ι)
    (CodeFamily.compPass_tensor R P Q) (R.compPass_mul' _) passPQ

/-- **Lemma 13.19 on a slot resolution: `F(P) ⊗_K F(Q) ≅ F(P ⊗ Q)`** at a component passing both
carriers and their tensor. -/
def carrierTensorIso (passP passQ passPQ) :
    BimCat.tensorObj (carrierData R P hV hp passP).letter (carrierData R Q hV hp passQ).letter ≅
      (carrierData R (P.tensor Q) hV hp passPQ).letter :=
  OpenedCarrierData.tensorIso (carrierData R P hV hp passP) (carrierData R Q hV hp passQ)
    (F.compPass (P.tensor Q) sort R.ι) (CodeFamily.compPass_tensor R P Q) (R.compPass_mul' _) passPQ

/-- The matrix of the tensor comparison of opened carriers is the tensor map compressed by the
    balanced embedding. -/
theorem mat_carrierTensorIso_hom (passP passQ passPQ) :
    BimCat.mat (carrierTensorIso R P Q hV hp passP passQ passPQ).hom =
      OpenedCarrierData.tensorMapB (carrierData R P hV hp passP) (carrierData R Q hV hp passQ)
        (F.compPass (P.tensor Q) sort R.ι) (CodeFamily.compPass_tensor R P Q) (R.compPass_mul' _)
        passPQ * (BimCat.bc (carrierData R P hV hp passP).letter (carrierData R Q hV hp passQ).letter).E :=
  rfl

variable {W : Type} [Fintype W] [DecidableEq W] (PW : F.Carrier W) {μ : Matrix W (W × W) ℂ}
  {u : Matrix W Unit ℂ} (hS : SpecialDaggerFrobeniusMatrix μ u 1)

end SymPlGH.Evaluation.Odd.Fine
