module

public import SymPlGH.Evaluation.Odd.Fine.OpenedBank
public import SymPlGH.Evaluation.Odd.Fine.OpenedTensorRules
public import SymPlGH.Evaluation.Odd.Fine.OpenedCoherence
public import SymPlGH.Evaluation.Odd.Fine.OpenedUnitCoherence

/-!
# The tensor rules and the coherence of the opened comparison on words (Lemma 13.19)

Lemma 13.19
(the tensor rule). On the words in opened carriers, the comparison `carrierTensorIso` satisfies the two
tensor rules for bimodule matrices on `K ⊗ Y` (`word_tensor_rules`, from `carrierTensorIso_rtensor` and
`carrierTensorIso_ltensor`) and is associative and unital (`word_coherence`, from
`carrierTensorIso_assoc`, `carrierTensorIso_leftUnit`, `carrierTensorIso_rightUnit`). So the actual
class of an opened bank on the words (`openedAct`) needs only the bank.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (P : ∀ a, F.Carrier (Y a))
  (pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ))

/-- The matrix of a compressed map is the compression by `V ⊗ₖ 1`. -/
theorem mat_cmpHom_V {D₁ D₂ : OpenedCarrierData R.specialDaggerFrobenius R.unitValue_eq_leftTrace hV hp}
    (g : Matrix (Fin k × D₂.Y) (Fin k × D₁.Y) ℂ) (hg : OpenedCarrierData.IsBimMat D₁ D₂ g) :
    BimCat.mat (OpenedCarrierData.cmpHom g hg) =
      (Vᴴ ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * g * (V ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) := by
  rw [OpenedCarrierData.mat_cmpHom, OpenedCarrierData.W_adj]
  rfl

/-- **The tensor rules on the words.** -/
theorem word_tensor_rules : TensorRules R hV hp P pass where
  right {u v} w _ hg hg' :=
    carrierTensorIso_rtensor R hV hp (wordCar P w) (pass u) (pass v) (pass w) (pass (.tensor u w))
      (pass (.tensor v w)) hg.1 hg.2 _ rfl _ (mat_cmpHom_V R hV hp _ hg')
  left {u v} w _ hg hg' :=
    carrierTensorIso_ltensor R hV hp (wordCar P w) (pass u) (pass v) (pass w) (pass (.tensor w u))
      (pass (.tensor w v)) hg.1 _ rfl _ (mat_cmpHom_V R hV hp _ hg')

/-- **The coherence of the comparison on the words.** -/
theorem word_coherence : WordCoherence R hV hp P pass where
  assoc u v w :=
    carrierTensorIso_assoc R hV hp (wordCar P u) (wordCar P v) (wordCar P w) (pass u) (pass v)
      (pass w) (pass (.tensor u v)) (pass (.tensor v w)) (pass (.tensor (.tensor u v) w))
      (pass (.tensor u (.tensor v w)))
  leftUnit u :=
    carrierTensorIso_leftUnit R hV hp (wordCar P u) (pass .empty) (pass u) (pass (.tensor .empty u))
  rightUnit u :=
    carrierTensorIso_rightUnit R hV hp (wordCar P u) (pass .empty) (pass u) (pass (.tensor u .empty))

/-- **The actual class of an opened bank on the words**, with its whole finite type. -/
abbrev wordAct (B : OpenedBank R hV hp P pass) :
    ActualClass (ReadWords.dagger (letterRead R hV hp P pass) (BimCat.bimMonoidalDagger)) :=
  openedAct R hV hp P pass B (word_tensor_rules R hV hp P pass) (word_coherence R hV hp P pass)

/-- The actual class of an opened bank on words has finite actual rays. -/
theorem wordAct_finite (B : OpenedBank R hV hp P pass) :
    ActualFiniteRays (wordAct R hV hp P pass B) :=
  openedAct_finite B _ _

end SymPlGH.Evaluation.Odd.Fine
