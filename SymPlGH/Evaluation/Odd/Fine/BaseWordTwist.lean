module

public import SymPlGH.Evaluation.Odd.Fine.FrameSlotConj
public import SymPlGH.Evaluation.Odd.Fine.TwistDual

/-!
# The slot action on the readings of base words (Lemma 13.27)

Lemma 13.27, Lemma 15.17 (the slot conjugates of the
actual maps).

At a full corner (`V Vᴴ = 1`), for a slot permutation `g`:

* `baseWordTwist`: the twisted unitary of the reading of a word in the opened letters, the balanced product of the
  slot actions `(Vᴴ α_g V) ⊗ 1` on its letters;
* `wordIso_twist`: the comparison of the reading of a word with the opening of its carrier intertwines the twisted
  unitary of the word with the slot action on the opened carrier;
* `cmpHom_slotConj`: the compression of the slot conjugate `(α_g ⊗ 1) G (α_g ⊗ 1)ᴴ` is the conjugate of the
  compression by the slot actions on the opened carriers;
* `frameAct_slotConj_twist`: **the conjugate of an actual map by the twisted unitaries of its words is actual**, when
  the bank contains the slot exchanges beside the words.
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
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg) (h_vv : V * Vᴴ = 1) (g : SlotPerm (F.slotCount sort))
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (P : ∀ a, F.Carrier (Y a))
  (pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ))

/-- **The slot action on the reading of a word in the opened letters**: the balanced product of the twisted
unitaries `(Vᴴ α_g V) ⊗ 1` of its letters. -/
def baseWordTwist : ∀ w : Word L, TwistIso (cornerSlotAut R hV h_vv g)
    (Words.real (letterRead R hV hp P pass) w) (Words.real (letterRead R hV hp P pass) w)
  | .empty => TwistIso.unit _ _
  | .letter b => carrierTwist R hV hp h_vv g (P b) (pass (.letter b))
  | .tensor u v => (baseWordTwist u).tensor (baseWordTwist v)

/-- **The reading of a word and the opening of its carrier are intertwined by the slot actions.** -/
theorem wordIso_twist (w : Word L) :
    (carrierTwist R hV hp h_vv g (wordCar P w) (pass w)).U * BimCat.mat (wordIso R hV hp P pass w).hom =
      BimCat.mat (wordIso R hV hp P pass w).hom * (baseWordTwist R hV hp h_vv g P pass w).U := by
  induction w with
  | empty => exact (twistUnitIso R hV hp h_vv g (pass .empty)).hom.comm
  | letter b =>
    have e : (wordIso R hV hp P pass (.letter b)).hom = 𝟙 _ := rfl
    rw [e, BimCat.mat_id]
    exact (Matrix.mul_one _).trans (Matrix.one_mul _).symm
  | tensor u v ihu ihv =>
    exact (((⟨(wordIso R hV hp P pass u).hom, (wordIso R hV hp P pass u).hom, ihu⟩ :
        (⟨_, _, baseWordTwist R hV hp h_vv g P pass u⟩ : Twisted (cornerRefFrobenius hV) (cornerSlotAut R hV h_vv g)) ⟶
          twistCarrier R hV hp h_vv g (wordCar P u) (pass u)) ⊗ₘ
      (⟨(wordIso R hV hp P pass v).hom, (wordIso R hV hp P pass v).hom, ihv⟩ :
        (⟨_, _, baseWordTwist R hV hp h_vv g P pass v⟩ : Twisted (cornerRefFrobenius hV) (cornerSlotAut R hV h_vv g)) ⟶
          twistCarrier R hV hp h_vv g (wordCar P v) (pass v))) ≫
      twistCarrierTensor R hV hp h_vv g (wordCar P u) (wordCar P v) (pass u) (pass v) (pass (.tensor u v))).comm

include h_vv in
/-- **The compression of a slot conjugate is the conjugate of the compression by the slot actions** on the opened
carriers: `F((α_g ⊗ 1) G (α_g ⊗ 1)ᴴ) = U_v F(G) U_uᴴ`. -/
theorem cmpHom_slotConj {u v : Word L} {G : Matrix (Fin k × wordTy Y v) (Fin k × wordTy Y u) ℂ}
    (hG : OpenedCarrierData.IsBimMat (wordData R hV hp P pass u) (wordData R hV hp P pass v) G) :
    BimCat.mat (OpenedCarrierData.cmpHom (kronConj (R.α g) G)
        (isBimMat_conj (D₁ := wordData R hV hp P pass u) (D₂ := wordData R hV hp P pass v) (slotAct_adj_mul R g)
          (R.α_unitary g) (slotAct_mul_hom R g) (slotAct_unit R g) (slotAct_pass R (wordCar P u) g)
          (slotAct_pass R (wordCar P v) g) hG)) =
      (carrierTwist R hV hp h_vv g (wordCar P v) (pass v)).U *
        BimCat.mat (OpenedCarrierData.cmpHom (D₁ := wordData R hV hp P pass u) (D₂ := wordData R hV hp P pass v) G
          hG) *
        ((carrierTwist R hV hp h_vv g (wordCar P u) (pass u)).U)ᴴ := by
  change (V ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ))ᴴ *
      ((R.α g ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) * G *
        (R.α g ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ))ᴴ) * (V ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)) =
    ((Vᴴ * R.α g * V) ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) *
        ((V ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ))ᴴ * G * (V ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ))) *
      ((Vᴴ * R.α g * V) ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ))ᴴ
  have e1 : ((Vᴴ * R.α g * V) ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) *
      (V ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ))ᴴ =
      (V ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ))ᴴ * (R.α g ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_assoc,
      h_vv, Matrix.mul_one, Matrix.one_mul]
  have e2 : (V ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)) *
      ((Vᴴ * R.α g * V) ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ))ᴴ =
      (R.α g ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ))ᴴ * (V ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)) := by
    rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      ← mul_kronecker_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h_vv, Matrix.one_mul, Matrix.mul_one]
  calc _ = (V ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ))ᴴ * (R.α g ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) *
        G * ((R.α g ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ))ᴴ *
          (V ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ))) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← e1, ← e2]
        simp only [Matrix.mul_assoc]

variable {R hV hp P pass}

set_option hygiene false in
local notation "cmpM" => OpenedCarrierData.cmpHom (D₁ := wordData R hV hp P pass u)
  (D₂ := wordData R hV hp P pass v) _ hb

include h_vv in
/-- **The conjugate of an actual map by the twisted unitaries of its words is actual** (Lemmas 13.27 and 15.17): for a
frame bank containing the slot exchanges beside the words, every actual map `φ` has an actual map `ψ` with
`ψ = U_v φ U_uᴴ`, the slot conjugate of `φ`. -/
theorem frameAct_slotConj_twist (B : FrameBank (sort := sort) (Y := Y) P)
    (hS : ∀ u, (F.slotExchange sort g ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)) ∈ B.mem u u)
    {u v : Word L} {φ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v}
    (hφ : φ ∈ (frameAct R hV hp P pass B).actual) :
    ∃ ψ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v,
      ψ ∈ (frameAct R hV hp P pass B).actual ∧
        BimCat.mat ψ.hom = (baseWordTwist R hV hp h_vv g P pass v).U * BimCat.mat φ.hom *
          ((baseWordTwist R hV hp h_vv g P pass u).U)ᴴ := by
  obtain ⟨G, ⟨hb, M, hM, rM, rfl⟩, e⟩ := hφ
  have hψ := frameAct_slotConj hV hp P pass B g hS hM rM hb
  have eφ : φ.hom = (wordIso R hV hp P pass u).hom ≫ (cmpM) ≫
      (wordIso R hV hp P pass v).inv := by
    have e' : (wordIso R hV hp P pass u).inv ≫ φ.hom ≫ (wordIso R hV hp P pass v).hom =
        (cmpM) := e
    rw [← e']
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  have tu := wordIso_twist R hV hp h_vv g P pass u
  have tv := wordIso_twist R hV hp h_vv g P pass v
  have iv : BimCat.mat (wordIso R hV hp P pass v).inv * BimCat.mat (wordIso R hV hp P pass v).hom = 1 := by
    rw [← BimCat.mat_comp, Iso.hom_inv_id, BimCat.mat_id]
  have vi : BimCat.mat (wordIso R hV hp P pass v).hom * BimCat.mat (wordIso R hV hp P pass v).inv = 1 := by
    rw [← BimCat.mat_comp, Iso.inv_hom_id, BimCat.mat_id]
  -- the slot action through the inverse comparison at `v`
  have tv' : BimCat.mat (wordIso R hV hp P pass v).inv * (carrierTwist R hV hp h_vv g (wordCar P v) (pass v)).U =
      (baseWordTwist R hV hp h_vv g P pass v).U * BimCat.mat (wordIso R hV hp P pass v).inv := by
    calc _ = BimCat.mat (wordIso R hV hp P pass v).inv * (carrierTwist R hV hp h_vv g (wordCar P v) (pass v)).U *
          (BimCat.mat (wordIso R hV hp P pass v).hom * BimCat.mat (wordIso R hV hp P pass v).inv) := by
          rw [vi, Matrix.mul_one]
      _ = BimCat.mat (wordIso R hV hp P pass v).inv *
          ((carrierTwist R hV hp h_vv g (wordCar P v) (pass v)).U * BimCat.mat (wordIso R hV hp P pass v).hom) *
          BimCat.mat (wordIso R hV hp P pass v).inv := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [tv, ← Matrix.mul_assoc, iv, Matrix.one_mul]
  -- the adjoint slot action through the comparison at `u`
  have tu' : ((carrierTwist R hV hp h_vv g (wordCar P u) (pass u)).U)ᴴ * BimCat.mat (wordIso R hV hp P pass u).hom =
      BimCat.mat (wordIso R hV hp P pass u).hom * ((baseWordTwist R hV hp h_vv g P pass u).U)ᴴ := by
    calc _ = ((carrierTwist R hV hp h_vv g (wordCar P u) (pass u)).U)ᴴ * BimCat.mat (wordIso R hV hp P pass u).hom *
          ((baseWordTwist R hV hp h_vv g P pass u).U * ((baseWordTwist R hV hp h_vv g P pass u).U)ᴴ) := by
          rw [(baseWordTwist R hV hp h_vv g P pass u).mul_adj, Matrix.mul_one]
      _ = ((carrierTwist R hV hp h_vv g (wordCar P u) (pass u)).U)ᴴ *
          (BimCat.mat (wordIso R hV hp P pass u).hom * (baseWordTwist R hV hp h_vv g P pass u).U) *
          ((baseWordTwist R hV hp h_vv g P pass u).U)ᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [← tu, ← Matrix.mul_assoc, (carrierTwist R hV hp h_vv g (wordCar P u) (pass u)).adj_mul,
            Matrix.one_mul]
  have key : BimCat.mat (slotConjHom hV hp P pass g hb).hom =
      (baseWordTwist R hV hp h_vv g P pass v).U * BimCat.mat φ.hom * ((baseWordTwist R hV hp h_vv g P pass u).U)ᴴ := by
    change BimCat.mat ((wordIso R hV hp P pass u).hom ≫ _ ≫ (wordIso R hV hp P pass v).inv) = _
    rw [BimCat.mat_comp, BimCat.mat_comp, cmpHom_slotConj R hV hp h_vv g P pass hb, eφ, BimCat.mat_comp,
      BimCat.mat_comp]
    simp only [Matrix.mul_assoc]
    rw [tu', ← Matrix.mul_assoc (BimCat.mat (wordIso R hV hp P pass v).inv), tv', Matrix.mul_assoc]
  exact ⟨_, hψ, key⟩

end SymPlGH.Evaluation.Odd.Fine
