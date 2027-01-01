module

public import SymPlGH.Evaluation.Odd.Fine.OpenedDualUnitary

/-!
# The opened composition of `End V` is the composition through the opened cap (Lemma 15.17)

Lemma 15.17,
Lemma 13.19.

For carriers `P = V`, `Q = Vᵛ` with a natural cap `Q ⊗ P → ℂ`, the opening of the composition
`(1 ⊗ cap ⊗ 1)` of `End V = P ⊗ Q` (written with the associators and the left unitor of the
carriers) is, through the tensor comparison `Φ`, the composition
`W ⊗ Wᵛ ⊗ W ⊗ Wᵛ → W ⊗ Wᵛ` through the opened cap `F(cap)` (`openedComposition_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

section Resolution

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
  (P : F.Carrier Y) (Q : F.Carrier Y')
  {capM : Matrix Unit (Y' × Y) ℂ}
  (hcap : CodeFamily.Carrier.Hom (Q.tensor P) (CodeFamily.Carrier.unitC F) capM)
  (pP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass P sort R.ι) (V * Vᴴ))
  (pQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass Q sort R.ι) (V * Vᴴ))
  (pU : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (CodeFamily.Carrier.unitC F) sort R.ι) (V * Vᴴ))
  (pPQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (P.tensor Q) sort R.ι) (V * Vᴴ))
  (pQP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (Q.tensor P) sort R.ι) (V * Vᴴ))
  (pE2 : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass ((P.tensor Q).tensor (P.tensor Q)) sort R.ι) (V * Vᴴ))
  (pP_QE : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (P.tensor (Q.tensor (P.tensor Q))) sort R.ι) (V * Vᴴ))
  (pP_QPQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (P.tensor ((Q.tensor P).tensor Q)) sort R.ι) (V * Vᴴ))
  (pP_UQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (P.tensor ((CodeFamily.Carrier.unitC F).tensor Q)) sort R.ι) (V * Vᴴ))

/-- **Lemma 15.17: the opened composition of `End V`**: the opening of `(1 ⊗ cap ⊗ 1)` (with the
associators and the left unitor of the carriers), after `Φ ⊗ Φ` and `Φ`, is the composition through
the opened cap. -/
theorem openedComposition_eq
    (pQ_E : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
      (F.compPass (Q.tensor (P.tensor Q)) sort R.ι) (V * Vᴴ))
    (pQP_Q : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
      (F.compPass ((Q.tensor P).tensor Q) sort R.ι) (V * Vᴴ))
    (pUQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
      (F.compPass ((CodeFamily.Carrier.unitC F).tensor Q) sort R.ι) (V * Vᴴ)) :
    ((carrierTensorIso R P Q hV hp pP pQ pPQ).hom ⊗ₘ (carrierTensorIso R P Q hV hp pP pQ pPQ).hom) ≫
        (carrierTensorIso R (P.tensor Q) (P.tensor Q) hV hp pPQ pPQ pE2).hom ≫
        carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc P Q (P.tensor Q)).adjoint pE2 pP_QE ≫
        carrierHom R hV hp ((CodeFamily.Carrier.Hom.id P).kron (CodeFamily.Carrier.Hom.assoc Q P Q))
          pP_QE pP_QPQ ≫
        carrierHom R hV hp ((CodeFamily.Carrier.Hom.id P).kron (hcap.kron (CodeFamily.Carrier.Hom.id Q)))
          pP_QPQ pP_UQ ≫
        carrierHom R hV hp ((CodeFamily.Carrier.Hom.id P).kron (CodeFamily.Carrier.hom_unitor Q))
          pP_UQ pPQ =
      (α_ _ _ _).hom ≫ ((carrierData R P hV hp pP).letter ◁ (α_ _ _ _).inv) ≫
        ((carrierData R P hV hp pP).letter ◁ (((carrierTensorIso R Q P hV hp pQ pP pQP).hom ≫
          carrierHom R hV hp hcap pQP pU ≫ (unitCarrierIso R hV hp pU).inv) ▷
            (carrierData R Q hV hp pQ).letter)) ≫
        ((carrierData R P hV hp pP).letter ◁ (λ_ _).hom) ≫ (carrierTensorIso R P Q hV hp pP pQ pPQ).hom := by
  have hidP : carrierHom R hV hp (CodeFamily.Carrier.Hom.id P) pP pP = 𝟙 _ :=
    OpenedCarrierData.openedHom_id _
  have hidQ : carrierHom R hV hp (CodeFamily.Carrier.Hom.id Q) pQ pQ = 𝟙 _ :=
    OpenedCarrierData.openedHom_id _
  -- the first associator
  have hA := carrierTensorIso_assoc R hV hp P Q (P.tensor Q) pP pQ pPQ pPQ pQ_E pE2 pP_QE
  -- the second associator
  have hA2 := carrierTensorIso_assoc' R hV hp Q P Q pQ pP pQ pQP pPQ pQP_Q pQ_E
  -- naturality on the right factor
  have hN1 := carrierTensorIso_natural R hV hp (CodeFamily.Carrier.Hom.id P)
    (CodeFamily.Carrier.Hom.assoc Q P Q) pP pQ_E pP_QE pP pQP_Q pP_QPQ
  rw [hidP, MonoidalCategory.id_tensorHom] at hN1
  have hN2 := carrierTensorIso_natural R hV hp (CodeFamily.Carrier.Hom.id P)
    (hcap.kron (CodeFamily.Carrier.Hom.id Q)) pP pQP_Q pP_QPQ pP pUQ pP_UQ
  rw [hidP, MonoidalCategory.id_tensorHom] at hN2
  have hN3 := carrierTensorIso_natural R hV hp (CodeFamily.Carrier.Hom.id P)
    (CodeFamily.Carrier.hom_unitor Q) pP pUQ pP_UQ pP pQ pPQ
  rw [hidP, MonoidalCategory.id_tensorHom] at hN3
  -- naturality on the left factor of `(QP)Q`
  have hN4 := carrierTensorIso_natural R hV hp hcap (CodeFamily.Carrier.Hom.id Q) pQP pQ pQP_Q pU pQ pUQ
  rw [hidQ, MonoidalCategory.tensorHom_id] at hN4
  -- the left unit
  have hL := carrierTensorIso_leftUnit R hV hp Q pU pQ pUQ
  have hL' : (carrierTensorIso R (CodeFamily.Carrier.unitC F) Q hV hp pU pQ pUQ).hom ≫
      carrierHom R hV hp (CodeFamily.Carrier.hom_unitor Q) pUQ pQ =
      ((unitCarrierIso R hV hp pU).inv ▷ (carrierData R Q hV hp pQ).letter) ≫ (λ_ _).hom := by
    rw [← hL]
    simp
  -- the inner composite on the last three letters
  have hin : ((carrierData R Q hV hp pQ).letter ◁ (carrierTensorIso R P Q hV hp pP pQ pPQ).hom) ≫
      (carrierTensorIso R Q (P.tensor Q) hV hp pQ pPQ pQ_E).hom ≫
      carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc Q P Q) pQ_E pQP_Q ≫
      carrierHom R hV hp (hcap.kron (CodeFamily.Carrier.Hom.id Q)) pQP_Q pUQ ≫
      carrierHom R hV hp (CodeFamily.Carrier.hom_unitor Q) pUQ pQ =
      (α_ _ _ _).inv ≫ (((carrierTensorIso R Q P hV hp pQ pP pQP).hom ≫
          carrierHom R hV hp hcap pQP pU ≫ (unitCarrierIso R hV hp pU).inv) ▷
            (carrierData R Q hV hp pQ).letter) ≫ (λ_ _).hom := by
    have e : ((carrierData R Q hV hp pQ).letter ◁ (carrierTensorIso R P Q hV hp pP pQ pPQ).hom) ≫
        (carrierTensorIso R Q (P.tensor Q) hV hp pQ pPQ pQ_E).hom ≫
        carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc Q P Q) pQ_E pQP_Q =
        (α_ _ _ _).inv ≫ ((carrierTensorIso R Q P hV hp pQ pP pQP).hom ▷
          (carrierData R Q hV hp pQ).letter) ≫ (carrierTensorIso R (Q.tensor P) Q hV hp pQP pQ pQP_Q).hom := by
      rw [← hA2]; simp
    rw [reassoc_of% e, reassoc_of% hN4, hL']
    simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
  have hin' := congrArg (fun f => (carrierData R P hV hp pP).letter ◁ f) hin
  simp only [MonoidalCategory.whiskerLeft_comp] at hin'
  have hnat := MonoidalCategory.associator_naturality_right (carrierData R P hV hp pP).letter
    (carrierData R Q hV hp pQ).letter (carrierTensorIso R P Q hV hp pP pQ pPQ).hom
  rw [MonoidalCategory.tensorHom_def', Category.assoc, reassoc_of% hA, reassoc_of% hN1,
    reassoc_of% hN2, hN3]
  erw [reassoc_of% hnat]
  rw [reassoc_of% hin']
  rfl

end Resolution

end SymPlGH.Evaluation.Odd
