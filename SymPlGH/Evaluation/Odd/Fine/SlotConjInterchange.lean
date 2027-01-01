module

public import SymPlGH.Evaluation.Odd.Fine.SlotConjTransport
public import SymPlGH.Evaluation.Odd.Fine.BankTransport

/-!
# The slot conjugate of a right whiskering commutes with a left whiskering (Lemma 13.25)

Lemma 13.25 (the interchange of the two tensor rules), Lemma 13.27 (the slot action is a unitary
automorphism that the passages intertwine).

* `slotConj_rtensor_ltensor`: **for bimodule matrices `G` (between the words `u`, `v`) and `H` (on the word `w`),
  the slot conjugate of `G` beside `w` after `H` carried past `u` is `H` carried past `v` after the slot conjugate of
  `G` beside `w`** (the interchange law, `OpenedCarrierData.rtensor_ltensor_interchange`, conjugated by `α_g`).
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

local notation "D" => wordData R hV hp P pass

/-- The conjugation by a product is the iterated conjugation. -/
theorem kronConj_kronConj' {X Ya Yb : Type} [Fintype X] [DecidableEq X] [Fintype Ya] [DecidableEq Ya]
    [Fintype Yb] [DecidableEq Yb] (a b : Matrix X X ℂ) (G : Matrix (X × Yb) (X × Ya) ℂ) :
    kronConj a (kronConj b G) = kronConj (a * b) G := by
  unfold kronConj
  have e1 : ((a * b) ⊗ₖ (1 : Matrix Yb Yb ℂ)) = (a ⊗ₖ (1 : Matrix Yb Yb ℂ)) * (b ⊗ₖ (1 : Matrix Yb Yb ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  have e2 : ((a * b) ⊗ₖ (1 : Matrix Ya Ya ℂ)) = (a ⊗ₖ (1 : Matrix Ya Ya ℂ)) * (b ⊗ₖ (1 : Matrix Ya Ya ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  rw [e1, e2, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- A matrix is the slot conjugate of its conjugate by the inverse permutation. -/
theorem kronConj_slot_inv (g : SlotPerm (F.slotCount sort)) {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya]
    [Fintype Yb] [DecidableEq Yb] (H : Matrix (Fin k × Yb) (Fin k × Ya) ℂ) :
    kronConj (R.α g) (kronConj (R.α g⁻¹) H) = H := by
  rw [kronConj_kronConj', ← R.α_mul, mul_inv_cancel, R.α_one]
  unfold kronConj
  rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- **The slot conjugate of a right whiskering commutes with a left whiskering**: for bimodule matrices `G` from `u`
to `v` and `H` on `w`, `α_g(G ⊗ 1_w) α_g* · (H carried past u) = (H carried past v) · α_g(G ⊗ 1_w) α_g*`. -/
theorem slotConj_rtensor_ltensor (g : SlotPerm (F.slotCount sort)) {u v w : Word L}
    (G : Matrix (Fin k × wordTy Y v) (Fin k × wordTy Y u) ℂ) (hG : OpenedCarrierData.IsBimMat (D u) (D v) G)
    (H : Matrix (Fin k × wordTy Y w) (Fin k × wordTy Y w) ℂ) (hH : OpenedCarrierData.IsBimMat (D w) (D w) H) :
    kronConj (R.α g) (rtensorMat G (wordTy Y w)) * ltensorMat (F.compPass (wordCar P u) sort R.ι) H =
      ltensorMat (F.compPass (wordCar P v) sort R.ι) H * kronConj (R.α g) (rtensorMat G (wordTy Y w)) := by
  have hH' : OpenedCarrierData.IsBimMat (D w) (D w) (kronConj (R.α g⁻¹) H) :=
    isBimMat_conj (D₁ := D w) (D₂ := D w) (slotAct_adj_mul R g⁻¹) (R.α_unitary g⁻¹) (slotAct_mul_hom R g⁻¹)
      (slotAct_unit R g⁻¹) (slotAct_pass R (wordCar P w) g⁻¹) (slotAct_pass R (wordCar P w) g⁻¹) hH
  have i := OpenedCarrierData.rtensor_ltensor_interchange (D u) (D v) (D w) (D w) hG hH'
  have lu : ltensorMat (F.compPass (wordCar P u) sort R.ι) H =
      kronConj (R.α g) (ltensorMat (F.compPass (wordCar P u) sort R.ι) (kronConj (R.α g⁻¹) H)) :=
    (congrArg _ (kronConj_slot_inv R g H).symm).trans
      (kronConj_ltensor (slotAct_adj_pass (wordCar P u) g) _)
  have lv : ltensorMat (F.compPass (wordCar P v) sort R.ι) H =
      kronConj (R.α g) (ltensorMat (F.compPass (wordCar P v) sort R.ι) (kronConj (R.α g⁻¹) H)) :=
    (congrArg _ (kronConj_slot_inv R g H).symm).trans
      (kronConj_ltensor (slotAct_adj_pass (wordCar P v) g) _)
  rw [lu, lv, ← kronConj_mul (slotAct_adj_mul R g), ← kronConj_mul (slotAct_adj_mul R g)]
  exact congrArg (kronConj (R.α g)) i
