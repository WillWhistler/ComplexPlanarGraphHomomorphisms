module

public import SymPlGH.Evaluation.Odd.Fine.BaseWordTwist

/-!
# The opened transport of the twisted conjugate of a map of base words (Lemma 13.27)

Lemma 13.27, Lemma 15.17 (the slot conjugates of the actual
maps).

At a full corner (`V Vᴴ = 1`), for a map `φ` of the readings of base words whose transport to the openings is the
compression of a bimodule matrix `G`, every map `ψ` with `ψ = U_v φ U_uᴴ` for the twisted unitaries of the words is
the slot conjugate of `φ`, and its transport is the compression of `α_g G α_gᴴ` (`twist_wordTransport`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.Spaces
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg} (h_vv : V * Vᴴ = 1) (g : SlotPerm (F.slotCount sort))
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ)}

include h_vv in
/-- **The twisted conjugate of a map of base words is its slot conjugate**: if `φ` transports to the compression of
`G`, every `ψ` with `ψ = U_v φ U_uᴴ` transports to the compression of `α_g G α_gᴴ`. -/
theorem twist_wordTransport {u v : Word L} {φ ψ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v}
    {G : Matrix (Fin k × wordTy Y v) (Fin k × wordTy Y u) ℂ}
    (hG : OpenedCarrierData.IsBimMat (wordData R hV hp P pass u) (wordData R hV hp P pass v) G)
    (eφ : (wordIso R hV hp P pass u).inv ≫ φ.hom ≫ (wordIso R hV hp P pass v).hom =
      OpenedCarrierData.cmpHom G hG)
    (hψ : BimCat.mat ψ.hom = (baseWordTwist R hV hp h_vv g P pass v).U * BimCat.mat φ.hom *
      ((baseWordTwist R hV hp h_vv g P pass u).U)ᴴ) :
    (wordIso R hV hp P pass u).inv ≫ ψ.hom ≫ (wordIso R hV hp P pass v).hom =
      OpenedCarrierData.cmpHom (kronConj (R.α g) G)
        (isBimMat_conj (D₁ := wordData R hV hp P pass u) (D₂ := wordData R hV hp P pass v) (slotAct_adj_mul R g)
          (R.α_unitary g) (slotAct_mul_hom R g) (slotAct_unit R g) (slotAct_pass R (wordCar P u) g)
          (slotAct_pass R (wordCar P v) g) hG) := by
  have eφ' : φ.hom = (wordIso R hV hp P pass u).hom ≫ OpenedCarrierData.cmpHom G hG ≫
      (wordIso R hV hp P pass v).inv := by
    rw [← eφ]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  have tu := wordIso_twist R hV hp h_vv g P pass u
  have tv := wordIso_twist R hV hp h_vv g P pass v
  have iv : BimCat.mat (wordIso R hV hp P pass v).inv * BimCat.mat (wordIso R hV hp P pass v).hom = 1 := by
    rw [← BimCat.mat_comp, Iso.hom_inv_id, BimCat.mat_id]
  have vi : BimCat.mat (wordIso R hV hp P pass v).hom * BimCat.mat (wordIso R hV hp P pass v).inv = 1 := by
    rw [← BimCat.mat_comp, Iso.inv_hom_id, BimCat.mat_id]
  have iu : BimCat.mat (wordIso R hV hp P pass u).inv * BimCat.mat (wordIso R hV hp P pass u).hom = 1 := by
    rw [← BimCat.mat_comp, Iso.hom_inv_id, BimCat.mat_id]
  have ui : BimCat.mat (wordIso R hV hp P pass u).hom * BimCat.mat (wordIso R hV hp P pass u).inv = 1 := by
    rw [← BimCat.mat_comp, Iso.inv_hom_id, BimCat.mat_id]
  -- the slot action through the comparison at `v`
  have tv' : (carrierTwist R hV hp h_vv g (wordCar P v) (pass v)).U * BimCat.mat (wordIso R hV hp P pass v).hom =
      BimCat.mat (wordIso R hV hp P pass v).hom * (baseWordTwist R hV hp h_vv g P pass v).U := tv
  -- the adjoint slot action through the comparison at `u`
  have tu' : BimCat.mat (wordIso R hV hp P pass u).inv * (carrierTwist R hV hp h_vv g (wordCar P u) (pass u)).Uᴴ =
      ((baseWordTwist R hV hp h_vv g P pass u).U)ᴴ * BimCat.mat (wordIso R hV hp P pass u).inv := by
    have h := congrArg Matrix.conjTranspose tu
    rw [conjTranspose_mul, conjTranspose_mul] at h
    calc _ = BimCat.mat (wordIso R hV hp P pass u).inv * (carrierTwist R hV hp h_vv g (wordCar P u) (pass u)).Uᴴ *
          (BimCat.mat (wordIso R hV hp P pass u).hom * BimCat.mat (wordIso R hV hp P pass u).inv) := by
          rw [ui, Matrix.mul_one]
      _ = BimCat.mat (wordIso R hV hp P pass u).inv *
          ((carrierTwist R hV hp h_vv g (wordCar P u) (pass u)).Uᴴ * BimCat.mat (wordIso R hV hp P pass u).hom) *
          BimCat.mat (wordIso R hV hp P pass u).inv := by simp only [Matrix.mul_assoc]
      _ = _ := by
          have hmid : (carrierTwist R hV hp h_vv g (wordCar P u) (pass u)).Uᴴ *
              BimCat.mat (wordIso R hV hp P pass u).hom =
              BimCat.mat (wordIso R hV hp P pass u).hom * ((baseWordTwist R hV hp h_vv g P pass u).U)ᴴ := by
            calc _ = (carrierTwist R hV hp h_vv g (wordCar P u) (pass u)).Uᴴ *
                  BimCat.mat (wordIso R hV hp P pass u).hom *
                  ((baseWordTwist R hV hp h_vv g P pass u).U * ((baseWordTwist R hV hp h_vv g P pass u).U)ᴴ) := by
                  rw [(baseWordTwist R hV hp h_vv g P pass u).mul_adj, Matrix.mul_one]
              _ = (carrierTwist R hV hp h_vv g (wordCar P u) (pass u)).Uᴴ *
                  (BimCat.mat (wordIso R hV hp P pass u).hom * (baseWordTwist R hV hp h_vv g P pass u).U) *
                  ((baseWordTwist R hV hp h_vv g P pass u).U)ᴴ := by simp only [Matrix.mul_assoc]
              _ = _ := by
                  rw [← tu, ← Matrix.mul_assoc, (carrierTwist R hV hp h_vv g (wordCar P u) (pass u)).adj_mul,
                    Matrix.one_mul]
          rw [hmid, ← Matrix.mul_assoc, iu, Matrix.one_mul]
  have cv : (carrierTwist R hV hp h_vv g (wordCar P v) (pass v)).U =
      BimCat.mat (wordIso R hV hp P pass v).hom * (baseWordTwist R hV hp h_vv g P pass v).U *
        BimCat.mat (wordIso R hV hp P pass v).inv := by
    rw [← tv', Matrix.mul_assoc, vi, Matrix.mul_one]
  have cu : ((carrierTwist R hV hp h_vv g (wordCar P u) (pass u)).U)ᴴ =
      BimCat.mat (wordIso R hV hp P pass u).hom * (((baseWordTwist R hV hp h_vv g P pass u).U)ᴴ *
        BimCat.mat (wordIso R hV hp P pass u).inv) := by
    rw [← tu', ← Matrix.mul_assoc, ui, Matrix.one_mul]
  apply BimCat.mat_injective
  rw [BimCat.mat_comp, BimCat.mat_comp, hψ, cmpHom_slotConj R hV hp h_vv g P pass hG, eφ', BimCat.mat_comp,
    BimCat.mat_comp, cv, cu]
  simp only [Matrix.mul_assoc]

end SymPlGH.Evaluation.Odd.Fine
