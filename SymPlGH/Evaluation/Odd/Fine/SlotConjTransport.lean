module

public import SymPlGH.Evaluation.Odd.Fine.WordInstances
public import SymPlGH.Evaluation.Odd.Fine.FrameSlotConj

/-!
# The transports of whiskered maps and the slot action (Lemma 13.25)

Section 13 (the tensor rule: the second branch is moved past `F(Y)` by `χ_Y`), Lemma 13.27 (at each type the
slot action `α_g` moving factor `i` to `g_s(i)` is a unitary algebra automorphism,
`α_gγ_i=γ_{g_s(i)}`, and the cables intertwine it).

For a map of the readings of words whose transport to the openings is the compression of a bimodule matrix `g`, the
transport of its left whiskering by a word is the compression of `g` carried past the carrier of the word
(`wordTransport_whiskerLeft_eq`), and of its right whiskering the compression of `g ⊗ 1`
(`wordTransport_whiskerRight_eq`). The conjugation by the compressed slot action commutes with both tensor rules
(`kronConj_ltensor_slot`, `kronConj_rtensor_slot`).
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

local notation "rd" => Words.real (letterRead R hV hp P pass)
local notation "D" => wordData R hV hp P pass

/-- The left tensor rule keeps the bimodule matrices on the words. -/
theorem isBimMat_ltensor_word {u v : Word L} (w : Word L) {g : Matrix (Fin k × wordTy Y v) (Fin k × wordTy Y u) ℂ}
    (hg : OpenedCarrierData.IsBimMat (D u) (D v) g) :
    OpenedCarrierData.IsBimMat (D (.tensor w u)) (D (.tensor w v)) (ltensor R P w g) :=
  OpenedCarrierData.isBimMat_ltensor (D w) (D u) (D v) _ (CodeFamily.compPass_tensor R _ _)
    (R.compPass_mul' _) (pass (.tensor w u)) _ (CodeFamily.compPass_tensor R _ _) (R.compPass_mul' _)
    (pass (.tensor w v)) hg

/-- The right tensor rule keeps the bimodule matrices on the words. -/
theorem isBimMat_rtensor_word {u v : Word L} (w : Word L) {g : Matrix (Fin k × wordTy Y v) (Fin k × wordTy Y u) ℂ}
    (hg : OpenedCarrierData.IsBimMat (D u) (D v) g) :
    OpenedCarrierData.IsBimMat (D (.tensor u w)) (D (.tensor v w)) (rtensor w g) :=
  OpenedCarrierData.isBimMat_rtensor (D u) (D v) (D w) _ (CodeFamily.compPass_tensor R _ _)
    (R.compPass_mul' _) (pass (.tensor u w)) _ (CodeFamily.compPass_tensor R _ _) (R.compPass_mul' _)
    (pass (.tensor v w)) hg

/-- **The transport of a left whiskering** is the compression of the matrix carried past the carrier of the word. -/
theorem wordTransport_whiskerLeft_eq {u v : Word L} (w : Word L) (f : rd u ⟶ rd v)
    {g : Matrix (Fin k × wordTy Y v) (Fin k × wordTy Y u) ℂ} (hg : OpenedCarrierData.IsBimMat (D u) (D v) g)
    (ef : wordTransport R hV hp P pass f = OpenedCarrierData.cmpHom g hg)
    (hg' : OpenedCarrierData.IsBimMat (D (.tensor w u)) (D (.tensor w v)) (ltensor R P w g)) :
    wordTransport R hV hp P pass (u := .tensor w u) (v := .tensor w v) (rd w ◁ f) =
      OpenedCarrierData.cmpHom _ hg' := by
  rw [← MonoidalCategory.id_tensorHom, wordTransport_tensor, wordTransport_id, ef, MonoidalCategory.id_tensorHom,
    ← (word_tensor_rules R hV hp P pass).left w hg hg', Iso.inv_hom_id_assoc]

/-- **The transport of a right whiskering** is the compression of the matrix tensored with the identity of the word. -/
theorem wordTransport_whiskerRight_eq {u v : Word L} (w : Word L) (f : rd u ⟶ rd v)
    {g : Matrix (Fin k × wordTy Y v) (Fin k × wordTy Y u) ℂ} (hg : OpenedCarrierData.IsBimMat (D u) (D v) g)
    (ef : wordTransport R hV hp P pass f = OpenedCarrierData.cmpHom g hg)
    (hg' : OpenedCarrierData.IsBimMat (D (.tensor u w)) (D (.tensor v w)) (rtensor w g)) :
    wordTransport R hV hp P pass (u := .tensor u w) (v := .tensor v w) (f ▷ rd w) =
      OpenedCarrierData.cmpHom _ hg' := by
  rw [← MonoidalCategory.tensorHom_id, wordTransport_tensor, wordTransport_id, ef, MonoidalCategory.tensorHom_id,
    ← (word_tensor_rules R hV hp P pass).right w hg hg', Iso.inv_hom_id_assoc]

variable {R}

/-- The left tensor rule on the words is the left tensor rule through the compressed passage. -/
theorem ltensor_eq_ltensorMat {u v : Word L} (w : Word L) (g : Matrix (Fin k × wordTy Y v) (Fin k × wordTy Y u) ℂ) :
    ltensor R P w g = ltensorMat (F.compPass (wordCar P w) sort R.ι) g := rfl

/-- The right tensor rule on the words is the right tensor rule. -/
theorem rtensor_eq_rtensorMat {u v : Word L} (w : Word L) (g : Matrix (Fin k × wordTy Y v) (Fin k × wordTy Y u) ℂ) :
    rtensor w g = rtensorMat g (wordTy Y w) := rfl

/-- The adjoint of the compressed slot action moves through the compressed passages. -/
theorem slotAct_adj_pass {Z : Type} [Fintype Z] [DecidableEq Z] (Q : F.Carrier Z) (g : SlotPerm (F.slotCount sort)) :
    F.compPass Q sort R.ι * ((R.α g)ᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) =
      ((1 : Matrix Z Z ℂ) ⊗ₖ (R.α g)ᴴ) * F.compPass Q sort R.ι := by
  have h := slotAct_pass R Q g
  have u1 : ((R.α g) ⊗ₖ (1 : Matrix Z Z ℂ)) * ((R.α g)ᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) = 1 := by
    rw [← mul_kronecker_mul, R.α_unitary g, Matrix.one_mul, one_kronecker_one]
  have u2 : ((1 : Matrix Z Z ℂ) ⊗ₖ (R.α g)ᴴ) * ((1 : Matrix Z Z ℂ) ⊗ₖ (R.α g)) = 1 := by
    rw [← mul_kronecker_mul, slotAct_adj_mul R g, Matrix.one_mul, one_kronecker_one]
  calc F.compPass Q sort R.ι * ((R.α g)ᴴ ⊗ₖ (1 : Matrix Z Z ℂ))
      = ((1 : Matrix Z Z ℂ) ⊗ₖ (R.α g)ᴴ) * ((1 : Matrix Z Z ℂ) ⊗ₖ (R.α g)) * F.compPass Q sort R.ι *
          ((R.α g)ᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) := by rw [u2, Matrix.one_mul]
    _ = ((1 : Matrix Z Z ℂ) ⊗ₖ (R.α g)ᴴ) * (F.compPass Q sort R.ι * ((R.α g) ⊗ₖ (1 : Matrix Z Z ℂ))) *
          ((R.α g)ᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) := by rw [h]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, u1, Matrix.mul_one]

/-- **The conjugation by the compressed slot action commutes with the left tensor rule on the words.** -/
theorem kronConj_ltensor_slot (g : SlotPerm (F.slotCount sort)) {u v : Word L} (w : Word L)
    (X : Matrix (Fin k × wordTy Y v) (Fin k × wordTy Y u) ℂ) :
    kronConj (R.α g) (ltensor R P w X) = ltensor R P w (kronConj (R.α g) X) := by
  rw [ltensor_eq_ltensorMat, ltensor_eq_ltensorMat]
  exact (kronConj_ltensor (slotAct_adj_pass (wordCar P w) g) X).symm

/-- **The conjugation by the compressed slot action commutes with the right tensor rule on the words.** -/
theorem kronConj_rtensor_slot (g : SlotPerm (F.slotCount sort)) {u v : Word L} (w : Word L)
    (X : Matrix (Fin k × wordTy Y v) (Fin k × wordTy Y u) ℂ) :
    kronConj (R.α g) (rtensor w X) = rtensor w (kronConj (R.α g) X) := by
  rw [rtensor_eq_rtensorMat, rtensor_eq_rtensorMat]
  exact (kronConj_rtensor X (wordTy Y w)).symm

/-- **The compressed bank is closed under the conjugation by the compressed slot action** (Lemma 13.27), when the bank
contains the slot exchanges beside the words: the conjugate of the compression of a regular member `M` is the
compression of the slot conjugate of `M`. -/
theorem compress_mem_kronConj (B : FrameBank (sort := sort) (Y := Y) P) (g : SlotPerm (F.slotCount sort))
    (hS : ∀ u, (F.slotExchange sort g ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)) ∈ B.mem u u)
    {u v : Word L} {x : Matrix (Fin k × wordTy Y v) (Fin k × wordTy Y u) ℂ}
    (hx : x ∈ (FrameBank.compress R hV hp P pass B).mem u v) :
    kronConj (R.α g) x ∈ (FrameBank.compress R hV hp P pass B).mem u v := by
  obtain ⟨hG, M, hM, rM, rfl⟩ := hx
  have hmem : slotConj g M ∈ B.mem u v := by
    have h := B.comp_mem (B.comp_mem (B.adjoint_mem (hS u)) hM) (hS v)
    rwa [← Matrix.mul_assoc] at h
  exact ⟨isBimMat_conj (D₁ := wordData R hV hp P pass u) (D₂ := wordData R hV hp P pass v)
      (slotAct_adj_mul R g) (R.α_unitary g) (slotAct_mul_hom R g) (slotAct_unit R g)
      (slotAct_pass R (wordCar P u) g) (slotAct_pass R (wordCar P v) g) hG, slotConj g M, hmem,
      regular_slotConj g rM, (cmp_slotConj R g M).symm⟩

/-- **The conjugation by the compressed slot action commutes with the left tensor rule between two openings**. -/
theorem kronConj_opening_ltensor (g : SlotPerm (F.slotCount sort)) {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya]
    [Fintype Yb] [DecidableEq Yb] {u v : Word L} (w : Word L)
    (Pa : Matrix (wordTy Y (.tensor w u)) Ya ℂ) (Pb : Matrix Yb (wordTy Y (.tensor w v)) ℂ)
    (X : Matrix (Fin k × wordTy Y v) (Fin k × wordTy Y u) ℂ) :
    kronConj (R.α g) (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ Pb) *
        (ltensor R P w X * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ Pa))) =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ Pb) * (ltensor R P w (kronConj (R.α g) X) *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ Pa)) := by
  rw [kronConj_mul (slotAct_adj_mul R g), kronConj_mul (slotAct_adj_mul R g), kronConj_opening (R.α_unitary g),
    kronConj_opening (R.α_unitary g), kronConj_ltensor_slot]

/-- **The conjugation by the compressed slot action commutes with the right tensor rule between two openings**. -/
theorem kronConj_opening_rtensor (g : SlotPerm (F.slotCount sort)) {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya]
    [Fintype Yb] [DecidableEq Yb] {u v : Word L} (w : Word L)
    (Pa : Matrix (wordTy Y (.tensor u w)) Ya ℂ) (Pb : Matrix Yb (wordTy Y (.tensor v w)) ℂ)
    (X : Matrix (Fin k × wordTy Y v) (Fin k × wordTy Y u) ℂ) :
    kronConj (R.α g) (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ Pb) * (rtensor w X * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ Pa))) =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ Pb) * (rtensor w (kronConj (R.α g) X) *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ Pa)) := by
  rw [kronConj_mul (slotAct_adj_mul R g), kronConj_mul (slotAct_adj_mul R g), kronConj_opening (R.α_unitary g),
    kronConj_opening (R.α_unitary g), kronConj_rtensor_slot]

/-- The conjugation by the compressed slot action keeps the idempotents. -/
theorem kronConj_idem (g : SlotPerm (F.slotCount sort)) {Ya : Type} [Fintype Ya] [DecidableEq Ya]
    {X : Matrix (Fin k × Ya) (Fin k × Ya) ℂ} (hX : X * X = X) :
    kronConj (R.α g) X * kronConj (R.α g) X = kronConj (R.α g) X := by
  rw [← kronConj_mul (slotAct_adj_mul R g), hX]

end SymPlGH.Evaluation.Odd.Fine
