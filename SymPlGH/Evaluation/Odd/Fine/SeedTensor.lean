module

public import SymPlGH.Evaluation.Odd.Fine.SeedNatural
public import SymPlGH.Evaluation.Odd.Fine.HostOpened

/-!
# Opened seeds beside an opened carrier (Section 15)

Lemma 13.19 (the opened tensor comparison is natural and unital),
Section 15 (the opened seeds).

For a vector `w` of a carrier `P` that is a natural map from the unit carrier, the opened seed of `w` is
the unit seed followed by the opening of `w` (`unit_seed_comp_carrierHom`). Beside an opened carrier `Q`
the seed of `w`, followed by the tensor comparison, is the opening of `w ⊗ 1` after the inverse unitor
(`seed_whiskerRight_tensorIso`, and `seed_whiskerLeft_tensorIso` on the other side).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] {P : F.Carrier Y} {Q : F.Carrier Z}

/-- **The opened seed of a natural vector is the unit seed followed by its opening.** -/
theorem unit_seed_comp_carrierHom {w : Matrix Y Unit ℂ} (hφ : Carrier.Hom (Carrier.unitC F) P w)
    (pU : CPass R V (Carrier.unitC F)) (pP : CPass R V P)
    (hw : (carrierData R P hV hp pP).PassesLiterally w) :
    (unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hφ pU pP = (carrierData R P hV hp pP).seed hw := by
  apply BimCat.mat_injective
  rw [BimCat.mat_comp]
  change BimCat.mat (carrierHom R hV hp hφ pU pP) *
      Fine.unitColumns _ (carrierData R (Carrier.unitC F) hV hp pU).letter.bim
        ((carrierData R (Carrier.unitC F) hV hp pU).seedVec (1 : Matrix Unit Unit ℂ)) =
    Fine.unitColumns _ (carrierData R P hV hp pP).letter.bim ((carrierData R P hV hp pP).seedVec w)
  rw [mat_comp_unitColumns]
  congr 1
  exact (OpenedCarrierData.one_kron_mul_seedCol (D₁ := carrierData R (Carrier.unitC F) hV hp pU)
    (D₂ := carrierData R P hV hp pP) w (1 : Matrix Unit Unit ℂ)).trans
    (congrArg (carrierData R P hV hp pP).seedCol (Matrix.mul_one w))

/-- **The opened seed beside an opened carrier**: `λ⁻¹ ≫ (seed w ▷ F(Q)) ≫ Φ_(P,Q) = F((w ⊗ 1) l⁻¹)`. -/
theorem seed_whiskerRight_tensorIso {w : Matrix Y Unit ℂ} (hφ : Carrier.Hom (Carrier.unitC F) P w)
    (pU : CPass R V (Carrier.unitC F)) (pP : CPass R V P) (pQ : CPass R V Q)
    (pUQ : CPass R V ((Carrier.unitC F).tensor Q)) (pPQ : CPass R V (P.tensor Q))
    (hw : (carrierData R P hV hp pP).PassesLiterally w) :
    (λ_ (carrierData R Q hV hp pQ).letter).inv ≫
        ((carrierData R P hV hp pP).seed hw ▷ (carrierData R Q hV hp pQ).letter) ≫
        (carrierTensorIso R P Q hV hp pP pQ pPQ).hom =
      carrierHom R hV hp ((Carrier.hom_unitor Q).adjoint.comp (hφ.kron (Carrier.Hom.id Q))) pQ pPQ := by
  rw [← unit_seed_comp_carrierHom R hV hp hφ pU pP hw, comp_whiskerRight, Category.assoc]
  have nat := carrierTensorIso_natural R hV hp hφ (Carrier.Hom.id Q) pU pQ pUQ pP pQ pPQ
  rw [carrierHom_id, MonoidalCategory.tensorHom_id] at nat
  rw [← nat, ← Category.assoc, ← Category.assoc, Category.assoc (λ_ _).inv,
    carrierTensorIso_leftUnit' R hV hp Q pU pQ pUQ, carrierHom_comp]

/-- **The opened seed on the other side of an opened carrier**:
`ρ⁻¹ ≫ (F(Q) ◁ seed w) ≫ Φ_(Q,P) = F((1 ⊗ w) r⁻¹)`. -/
theorem seed_whiskerLeft_tensorIso {w : Matrix Y Unit ℂ} (hφ : Carrier.Hom (Carrier.unitC F) P w)
    (pU : CPass R V (Carrier.unitC F)) (pP : CPass R V P) (pQ : CPass R V Q)
    (pQU : CPass R V (Q.tensor (Carrier.unitC F))) (pQP : CPass R V (Q.tensor P))
    (hw : (carrierData R P hV hp pP).PassesLiterally w) :
    (ρ_ (carrierData R Q hV hp pQ).letter).inv ≫
        ((carrierData R Q hV hp pQ).letter ◁ (carrierData R P hV hp pP).seed hw) ≫
        (carrierTensorIso R Q P hV hp pQ pP pQP).hom =
      carrierHom R hV hp ((Carrier.hom_rightUnitor Q).adjoint.comp ((Carrier.Hom.id Q).kron hφ)) pQ pQP := by
  rw [← unit_seed_comp_carrierHom R hV hp hφ pU pP hw, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have nat := carrierTensorIso_natural R hV hp (Carrier.Hom.id Q) hφ pQ pU pQU pQ pP pQP
  rw [carrierHom_id, MonoidalCategory.id_tensorHom] at nat
  rw [← nat, ← Category.assoc, ← Category.assoc, Category.assoc (ρ_ _).inv,
    carrierTensorIso_rightUnit' R hV hp Q pU pQ pQU, carrierHom_comp]

end SymPlGH.Evaluation.Odd.Fine
