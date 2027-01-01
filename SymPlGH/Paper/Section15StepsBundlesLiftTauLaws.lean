module

public import SymPlGH.Paper.Section15StepsBundlesLiftTau

/-!
# Section 15.11, Lemma 15.56: the passage of the further lists through `X ⊗ H ⊗ M` satisfies (13.passage)

The passage `Ψ` of the list wire `ℛ` of the further lists through the space `X ⊗ H ⊗ M` of the lift (`besidePass`):
it is unitary, it carries the unit of `ℛ` across and it satisfies the second condition of (13.passage) for the
product of `ℛ`, when its two parts (through `H`, and through `X ⊗ M`) do (Lemma 13.10(a)).

* `UnitAcross`, `unitAcross_iff`: the first condition of (13.passage), the unit of `ℛ` carried across;
* `framePassage_unitAcross`, `listRhoPass_tail_unitAcross`, `successiveCarrierPassage_unitAcross`;
* `passNatural_mul_of_leftProductLaw`: the second condition, from the product law read leftwards;
* `besidePass_unitary`, `besidePass_leftProductLaw`, `besidePass_unitAcross`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
  SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {W W' R : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W'] [Fintype R] [DecidableEq R]

/-- **The unit of `ℛ` (the constant vector) is carried across** by a passage `P : ℛ ⊗ W → W ⊗ ℛ`, in entries. -/
def UnitAcross (P : Matrix (W × R) (R × W) ℂ) : Prop :=
  ∀ (w : W) (r : R) (w' : W), ∑ a, P (w, r) (a, w') = if w = w' then 1 else 0

/-- The constant vector of `ℛ`, the unit of the list algebra, as a column. -/
def furtherUnitCol (R : Type) : Matrix R Unit ℂ := Matrix.of fun _ _ => 1

theorem unitAcross_iff (P : Matrix (W × R) (R × W) ℂ) :
    UnitAcross P ↔ MatrixPassNatural unitCarrierPassage P (furtherUnitCol R) := by
  rw [matrixPassNatural_unit_iff]
  simp only [furtherUnitCol, of_apply, mul_one]
  rfl

/-- Successive passages carry the unit across. -/
theorem successiveCarrierPassage_unitAcross (A : Matrix (W × R) (R × W) ℂ) (B : Matrix (W' × R) (R × W') ℂ)
    (hA : UnitAcross A) (hB : UnitAcross B) : UnitAcross (successiveCarrierPassage A B) := by
  rintro ⟨x, y⟩ r ⟨x', y'⟩
  simp only [successiveCarrierPassage_apply]
  rw [Finset.sum_comm]
  have e : ∀ v, ∑ a, A (x, v) (a, x') * B (y, r) (v, y') = (if x = x' then 1 else 0) * B (y, r) (v, y') := by
    intro v
    rw [← Finset.sum_mul, hA]
  simp only [e, ← Finset.mul_sum, hB]
  have hB' : ∀ w r w', ∑ a, B (w, r) (a, w') = if w = w' then 1 else 0 := hB
  by_cases hx : x = x' <;> by_cases hy : y = y' <;> simp [hx, hy, hB']

/-- Reindexing the passed wire keeps the unit carried across. -/
theorem unitAcross_reindex (P : Matrix (W × R) (R × W) ℂ) (e : W' ≃ W) (h : UnitAcross P) :
    UnitAcross (P.submatrix (Prod.map e id) (Prod.map id e)) := by
  intro w r w'
  simp only [submatrix_apply, Prod.map, id]
  rw [h]
  by_cases hw : w = w' <;> simp [hw, e.injective.eq_iff]

/-- Reindexing the passed wire keeps the product law read leftwards. -/
theorem leftProductLaw_reindex (P : Matrix (W × R) (R × W) ℂ) (m : Matrix R (R × R) ℂ) (e : W' ≃ W)
    (h : LeftProductLaw P m) : LeftProductLaw (P.submatrix (Prod.map e id) (Prod.map id e)) m := by
  intro ra n n₂ y z
  simp only [submatrix_apply, Prod.map, id]
  rw [h ra (e n) (e n₂) y z]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  exact (e.sum_comp (fun n₄ => m ra (a, b) * star (P (e n₂, y) (a, n₄)) * star (P (n₄, z) (b, e n)))).symm

/-- Reindexing the passed wire keeps unitarity. -/
theorem unitary_reindex (P : Matrix (W × R) (R × W) ℂ) (e : W' ≃ W) (h : P * Pᴴ = 1 ∧ Pᴴ * P = 1) :
    P.submatrix (Prod.map e id) (Prod.map id e) * (P.submatrix (Prod.map e id) (Prod.map id e))ᴴ = 1 ∧
      (P.submatrix (Prod.map e id) (Prod.map id e))ᴴ * P.submatrix (Prod.map e id) (Prod.map id e) = 1 := by
  have e1 : (Prod.map e id : W' × R → W × R) = ⇑(Equiv.prodCongr e (Equiv.refl R)) := rfl
  have e2 : (Prod.map id e : R × W' → R × W) = ⇑(Equiv.prodCongr (Equiv.refl R) e) := rfl
  rw [e1, e2, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, h.1, h.2, submatrix_one_equiv,
    submatrix_one_equiv]
  exact ⟨rfl, rfl⟩

/-- Successive unitary passages are unitary. -/
theorem successiveCarrierPassage_unitary' (A : Matrix (W × R) (R × W) ℂ) (B : Matrix (W' × R) (R × W') ℂ)
    (hA : A * Aᴴ = 1 ∧ Aᴴ * A = 1) (hB : B * Bᴴ = 1 ∧ Bᴴ * B = 1) :
    successiveCarrierPassage A B * (successiveCarrierPassage A B)ᴴ = 1 ∧
      (successiveCarrierPassage A B)ᴴ * successiveCarrierPassage A B = 1 := by
  have hu := successiveCablePassage_unitary Aᴴ Bᴴ (by rw [conjTranspose_conjTranspose]; exact hA.1)
    (by rw [conjTranspose_conjTranspose]; exact hA.2) (by rw [conjTranspose_conjTranspose]; exact hB.1)
    (by rw [conjTranspose_conjTranspose]; exact hB.2)
  simp only at hu
  rw [successiveCarrierPassage, conjTranspose_conjTranspose]
  exact ⟨hu.1, hu.2⟩

/-- **The second condition of (13.passage)**: a unitary passage whose inverse respects the product of `ℛ` satisfies
`P (m ⊗ 1) = (1 ⊗ m)(P ⊗ 1)(1 ⊗ P)`. -/
theorem passNatural_mul_of_leftProductLaw (P : Matrix (W × R) (R × W) ℂ) (m : Matrix R (R × R) ℂ)
    (hu : P * Pᴴ = 1 ∧ Pᴴ * P = 1) (h : LeftProductLaw P m) : MatrixPassNatural (successiveCablePassage P P) P m := by
  rw [leftProductLaw_iff] at h
  unfold CommutesPass at h
  have hS := successiveCablePassage_unitary P P hu.2 hu.1 hu.2 hu.1
  have e : successiveCarrierPassage Pᴴ Pᴴ = (successiveCablePassage P P)ᴴ := by
    rw [successiveCarrierPassage, conjTranspose_conjTranspose]
  rw [e] at h
  unfold MatrixPassNatural
  calc P * (m ⊗ₖ (1 : Matrix W W ℂ))
      = P * ((m ⊗ₖ (1 : Matrix W W ℂ)) * ((successiveCablePassage P P)ᴴ * successiveCablePassage P P)) := by
        rw [hS.1, Matrix.mul_one]
    _ = P * (Pᴴ * ((1 : Matrix W W ℂ) ⊗ₖ m)) * successiveCablePassage P P := by
        rw [h]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← Matrix.mul_assoc, hu.1, Matrix.one_mul]

end Generic

section Frames

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) {K : ℕ} (w : Fin K → σ)
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The passage of the lists through a carrier carries the unit across** (Lemma 13.19(a)). -/
theorem framePassage_unitAcross (P : F.Carrier Y) : UnitAcross (F.framePassage P w) := by
  intro y r y'
  have h := congrFun (congrFun (cableBlocks_rowSum (fun i => P.pass (w i)) (fun i => (P.magic (w i)).rowSum) r) y) y'
  simp only [Matrix.sum_apply, Matrix.one_apply] at h
  exact h

end Frames

section Tail

variable (F : CodeFamily Bool) {P : ℕ} (t : Fin P → Bool)

/-- **The crossing of the further lists, summed over the incoming further list**, is the identity of the lists. -/
theorem sum_tailCross_in : ∀ {N : ℕ} (s : Fin N → Bool) (w y : F.Tup s) (zt : F.Tup t),
    ∑ xt, F.tailCross t s w y zt xt = if w = y then 1 else 0
  | 0, s, w, y, zt => by
    have hw : w = y := funext fun i => i.elim0
    simp [CodeFamily.tailCross, hw]
  | N + 1, s, w, y, zt => by
    simp only [F.tailCross_succ t s]
    rw [Finset.sum_comm]
    have hr : ∀ A : F.Tup t, ∑ xt, cableBlocks (fun j => F.cross (t j) (s 0)) A xt (w 0) (y 0) =
        if w 0 = y 0 then 1 else 0 := by
      intro A
      have h := congrFun (congrFun (cableBlocks_rowSum (fun j => F.cross (t j) (s 0))
        (fun j => (F.magic (t j) (s 0)).rowSum) A) (w 0)) (y 0)
      simp only [Matrix.sum_apply, Matrix.one_apply] at h
      exact h
    simp only [← Finset.sum_mul, hr, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
    have ih := sum_tailCross_in (Fin.tail s) (Fin.tail w) (Fin.tail y) zt
    by_cases h0 : w 0 = y 0
    · rw [if_pos h0]
      rw [ih]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (funext fun i => Fin.cases (motive := fun i => w i = y i) h0 (fun j => congrFun h1 j) i) h2
      · exact absurd (by subst h2; rfl) h1
      · rfl
    · rw [if_neg h0]
      rw [if_neg]
      intro h
      exact h0 (congrFun h 0)

end Tail

section TailRho

variable (F : CodeFamily Bool) {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool)

/-- **The passage of the further lists through the lists carries the unit of `ℛ` across.** -/
theorem listRhoPass_tail_unitAcross : UnitAcross (listRhoPass F s (longTailCarrier F t)) := by
  intro z r x
  have e : ∀ a, listRhoPass F s (longTailCarrier F t) (z, r) (a, x) = F.tailCross t s z x r a := by
    intro a
    change star (cableBlocks (fun i => (longTailCarrier F t).pass (s i)) x z a r) = _
    rw [F.star_cableBlocks_of_cross (longTailCarrier F t) t (Equiv.refl _) (longTailCarrier_cross F t) s]
    rfl
  simp only [e]
  exact sum_tailCross_in F t s z x r

/-- **The passage `Φ_Y` of `ℛ` through `𝒩 ⊗ Y`** (through the lists, then `Y`) carries the unit across, is unitary,
and has the product law read leftwards. -/
theorem furtherPass_unitAcross {Y : Type} [Fintype Y] [DecidableEq Y] (Pc : F.Carrier Y) :
    UnitAcross (successiveCarrierPassage (listRhoPass F s (longTailCarrier F t)) (F.framePassage Pc t)) :=
  successiveCarrierPassage_unitAcross _ _ (listRhoPass_tail_unitAcross F s t) (framePassage_unitAcross F t Pc)

end TailRho

section Beside

variable (F : CodeFamily Bool) {P : ℕ} (t : Fin P → Bool)
  {Xo Hh Mm : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Hh] [DecidableEq Hh] [Fintype Mm] [DecidableEq Mm]

/-- The coordinates `X ⊗ (H ⊗ M) = H ⊗ (X ⊗ M)`. -/
def besideEquiv (Xo Hh Mm : Type) : Xo × (Hh × Mm) ≃ Hh × (Xo × Mm) where
  toFun p := (p.2.1, (p.1, p.2.2))
  invFun p := (p.2.1, (p.1, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The passage through `X ⊗ H ⊗ M` is the successive passage through `H` and `X ⊗ M`**, reindexed. -/
theorem besidePass_eq (ΦH : Matrix (Hh × F.Tup t) (F.Tup t × Hh) ℂ)
    (ΦN : Matrix ((Xo × Mm) × F.Tup t) (F.Tup t × (Xo × Mm)) ℂ) :
    besidePass F t ΦH ΦN = (successiveCarrierPassage ΦH ΦN).submatrix (Prod.map (besideEquiv Xo Hh Mm) id)
      (Prod.map id (besideEquiv Xo Hh Mm)) := by
  ext ⟨⟨x, h, m⟩, r⟩ ⟨a, ⟨x', h', m'⟩⟩
  simp only [besidePass, of_apply, submatrix_apply, Prod.map, id, besideEquiv, Equiv.coe_fn_mk,
    successiveCarrierPassage_apply]

theorem besidePass_unitary (ΦH : Matrix (Hh × F.Tup t) (F.Tup t × Hh) ℂ)
    (ΦN : Matrix ((Xo × Mm) × F.Tup t) (F.Tup t × (Xo × Mm)) ℂ) (hH : ΦH * ΦHᴴ = 1 ∧ ΦHᴴ * ΦH = 1)
    (hN : ΦN * ΦNᴴ = 1 ∧ ΦNᴴ * ΦN = 1) :
    besidePass F t ΦH ΦN * (besidePass F t ΦH ΦN)ᴴ = 1 ∧ (besidePass F t ΦH ΦN)ᴴ * besidePass F t ΦH ΦN = 1 := by
  rw [besidePass_eq]
  exact unitary_reindex _ _ (successiveCarrierPassage_unitary' ΦH ΦN hH hN)

theorem besidePass_leftProductLaw (ΦH : Matrix (Hh × F.Tup t) (F.Tup t × Hh) ℂ)
    (ΦN : Matrix ((Xo × Mm) × F.Tup t) (F.Tup t × (Xo × Mm)) ℂ) (hH : LeftProductLaw ΦH (F.frameMul t))
    (hN : LeftProductLaw ΦN (F.frameMul t)) : LeftProductLaw (besidePass F t ΦH ΦN) (F.frameMul t) := by
  rw [besidePass_eq]
  exact leftProductLaw_reindex _ _ _ (leftProductLaw_successive _ _ _ hH hN)

theorem besidePass_unitAcross (ΦH : Matrix (Hh × F.Tup t) (F.Tup t × Hh) ℂ)
    (ΦN : Matrix ((Xo × Mm) × F.Tup t) (F.Tup t × (Xo × Mm)) ℂ) (hH : UnitAcross ΦH) (hN : UnitAcross ΦN) :
    UnitAcross (besidePass F t ΦH ΦN) := by
  rw [besidePass_eq]
  exact unitAcross_reindex _ _ (successiveCarrierPassage_unitAcross _ _ hH hN)

end Beside

end SymPlGH.Paper.Section15Steps
