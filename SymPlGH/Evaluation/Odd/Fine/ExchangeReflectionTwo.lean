module

public import SymPlGH.Evaluation.Odd.Fine.ExchangeReflection
public import SymPlGH.Evaluation.Odd.Fine.SlotOrderSector

/-!
# Reflection of an equation through the erasure of two slot exchanges of different sorts (Section 15)

Lemma 15.16 and Lemma 15.17 (`K := A ⊗ B`, `A` with one slot of each sort): a
second pair of slots `b₁ b₂`, one of each sort, before the last two slots `C`, is reached from `C` by two exchanges
`S₁`, `S₂` of different sorts. An expression in cell matrices (opened by the slots before the last two and regular), in
`S₁ ⊗ 1` and in `S₂ ⊗ 1` vanishes as soon as the regular readings of the four expressions with the exchanges erased in
all four ways vanish.

* `CellRelated₂ w S₁ S₂ G G₁ G₂ G₁₂`: an expression `G`, the same with `S₁` erased (`G₁`), with `S₂` erased (`G₂`) and
  with both erased (`G₁₂`); `CellRelated₂.erase₁`, `CellRelated₂.erase₂` give the one-exchange relations
  `CellRelated w S₂ G₁ G₁₂` and `CellRelated w S₁ G₂ G₁₂`.
* `CellRelated₂.slide`: a test fixed by `S₁` on both sides, commuting with `S₂` and with the cell matrices slides
  through the expression, deleting `S₁`.
* `CellRelated₂.conj`, `CellRelated₂.peel`: the relation under a change of the order of the slots and the forgetting of
  a first slot that is neither `b₁` nor `b₂`.
* `CellRelated₂.eq_zero_base`: on four slots `b₁ b₂ C` the regular projection is `(1 − e₂)(1 − e₁)` with `e₁`, `e₂` the
  pair tests of `b₁`, `b₂` with the slots of `C` of their sorts, so `G = Q G + e₂ G + (1 − e₂) e₁ G` with
  `e₂ G = e₂ G₂` and `(1 − e₂) e₁ G = (1 − e₂) e₁ G₁`.
* `reflect₂`: **the reflection** (`Reflect₂`), by recursion on the slots before the last two, moving `b₁`, `b₂`
  to the front by the exchanges of the first two and of the second and the third slot (`PairOpened.frontSwap`,
  `PairOpened.secondSwap`); `G₁ = 0` and `G₂ = 0` by the one-exchange reflection `CellRelated.eq_zero_swap`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition Equiv
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}

/-! ### Tests and exchanges on the sector -/

section Sector

variable {m : ℕ} (w : Fin (m + 2) → σ)

/-- **The pair test of two slots read on the sector.** -/
abbrev sectorTest (k l : Fin (m + 2)) : Matrix (F.Tup w) (F.Tup w) ℂ :=
  (F.sectorMat w)ᴴ * F.fTest m k l * F.sectorMat w

/-- The sort list is unchanged by the exchange of two slots of one sort. -/
theorem sort_swap_eq {i j : Fin (m + 2)} (hij : w i = w j) : ∀ x, w x = w ((swap i j)⁻¹ x) := by
  intro x
  rw [swap_inv, swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, hij]
  · rw [h2, hij]
  · rfl

/-- **The exchange of two slots of one sort commutes with the pair test of two other slots.** -/
theorem swapExchange_sectorTest_comm {i j k l : Fin (m + 2)} (hij : w i = w j) (hki : k ≠ i) (hkj : k ≠ j)
    (hli : l ≠ i) (hlj : l ≠ j) :
    F.swapExchange w i j * sectorTest w k l = sectorTest w k l * F.swapExchange w i j := by
  have hw := sort_swap_eq w hij
  have hcov := physicalCopyPairTest_covariant F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix (swap i j) k l
  rw [swap_apply_of_ne_of_ne hki hkj, swap_apply_of_ne_of_ne hli hlj] at hcov
  have hρT : F.fρ m (swap i j) * F.fTest m k l = F.fTest m k l * F.fρ m (swap i j) := by
    have e : F.fρ m (swap i j) * F.fTest m k l * F.fρ m (swap i j)⁻¹ = F.fTest m k l := hcov
    calc F.fρ m (swap i j) * F.fTest m k l
        = F.fρ m (swap i j) * F.fTest m k l * (F.fρ m (swap i j)⁻¹ * F.fρ m (swap i j)) := by
          rw [← map_mul, inv_mul_cancel, map_one, Matrix.mul_one]
      _ = F.fTest m k l * F.fρ m (swap i j) := by rw [← Matrix.mul_assoc, e]
  have hTΛ := F.fTest_sortProjection m k l w
  have hρΛ := F.fρ_sortProjection_order (π := swap i j) hw
  have e1 : (F.sectorMat w)ᴴ * F.fρ m (swap i j) * F.sectorMat w *
      ((F.sectorMat w)ᴴ * F.fTest m k l * F.sectorMat w) =
      (F.sectorMat w)ᴴ * (F.fρ m (swap i j) * F.fTest m k l) * F.sectorMat w := by
    calc _ = (F.sectorMat w)ᴴ * F.fρ m (swap i j) * ((F.sectorMat w * (F.sectorMat w)ᴴ) * F.fTest m k l *
          F.sectorMat w) := by simp only [Matrix.mul_assoc]
      _ = (F.sectorMat w)ᴴ * F.fρ m (swap i j) * (F.fTest m k l * (F.sortProjection w * F.sectorMat w)) := by
          rw [F.sectorMat_range w, ← hTΛ]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [F.sortProjection_sectorMat]; simp only [Matrix.mul_assoc]
  have e2 : (F.sectorMat w)ᴴ * F.fTest m k l * F.sectorMat w *
      ((F.sectorMat w)ᴴ * F.fρ m (swap i j) * F.sectorMat w) =
      (F.sectorMat w)ᴴ * (F.fTest m k l * F.fρ m (swap i j)) * F.sectorMat w := by
    calc _ = (F.sectorMat w)ᴴ * F.fTest m k l * ((F.sectorMat w * (F.sectorMat w)ᴴ) * F.fρ m (swap i j) *
          F.sectorMat w) := by simp only [Matrix.mul_assoc]
      _ = (F.sectorMat w)ᴴ * F.fTest m k l * (F.fρ m (swap i j) * (F.sortProjection w * F.sectorMat w)) := by
          rw [F.sectorMat_range w, ← hρΛ]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [F.sortProjection_sectorMat]; simp only [Matrix.mul_assoc]
  unfold CodeFamily.swapExchange
  rw [e1, e2, hρT]

/-- An exchange of two slots of one sort commutes with the regular projection. -/
theorem swapExchange_regular (i j : Fin (m + 2)) :
    F.swapExchange w i j * F.regularProjectionOn w = F.regularProjectionOn w * F.swapExchange w i j :=
  F.orderMat_regular (w := w) (w' := w) (π := swap i j)

end Sector

section HeadKron

variable {n : ℕ} (w : Fin ((n + 1) + 2) → σ)

/-- The head Kronecker product is additive on differences. -/
theorem headKron_sub (A B : Matrix (F.Tup (CodeFamily.tailSort w)) (F.Tup (CodeFamily.tailSort w)) ℂ) :
    F.headKron w (A - B) = F.headKron w A - F.headKron w B := by
  ext x y
  simp only [CodeFamily.headKron, of_apply, Matrix.sub_apply]
  split_ifs <;> simp

/-- The head Kronecker product is multiplicative. -/
theorem headKron_mul (A B : Matrix (F.Tup (CodeFamily.tailSort w)) (F.Tup (CodeFamily.tailSort w)) ℂ) :
    F.headKron w (A * B) = F.headKron w A * F.headKron w B := by
  ext x y
  simp only [CodeFamily.headKron, of_apply, Matrix.mul_apply]
  rw [F.sum_tup_succ w]
  simp only [Fin.cons_zero, Fin.tail_cons, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    mul_ite, mul_zero]
  rw [Finset.sum_eq_single (y 0) (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ _) h)]
  simp

/-- The head Kronecker product commutes with adjoints. -/
theorem headKron_conjTranspose (A : Matrix (F.Tup (CodeFamily.tailSort w)) (F.Tup (CodeFamily.tailSort w)) ℂ) :
    (F.headKron w A)ᴴ = F.headKron w Aᴴ := by
  ext x y
  simp only [CodeFamily.headKron, of_apply, conjTranspose_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · exact star_zero _

/-- **The test of slot `1` and slot `j + 2`, read on the sector, is the identity of slot `0` beside the head test of
the other slots.** -/
theorem headKron_headTest {n : ℕ} (w : Fin (((n + 1) + 1) + 2) → σ) (j : Fin (n + 2)) :
    F.headKron w (F.headTest (CodeFamily.tailSort w) j) = sectorTest w 1 j.succ.succ := by
  show F.headKron w ((F.sectorMat (CodeFamily.tailSort w))ᴴ * F.fTest (n + 1) 0 j.succ *
    F.sectorMat (CodeFamily.tailSort w)) = _
  rw [← F.sectorMat_localize_succ w]
  have hloc : localizeMatrix (Fin.succEmb ((n + 1) + 2)) (F.fTest (n + 1) 0 j.succ) =
      F.fTest ((n + 1) + 1) 1 j.succ.succ := by
    have e := physicalCopyPairTest_localize F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix
      F.fR_natural (Fin.succEmb ((n + 1) + 2)) (succEmb_consecutive ((n + 1) + 1)) 0 j.succ
    simp only [Fin.coe_succEmb, Fin.succ_zero_eq_one] at e
    exact e
  rw [hloc]

/-- **A matrix opened by its first slot commutes with `1 ⊗ A` when its matrix of the other slots commutes with `A`.** -/
theorem FirstOpened.headKron_comm {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]
    {M : Matrix (F.Tup w × Yb) (F.Tup w × Ya) ℂ}
    {g : Matrix (F.Tup (slotTail w) × Yb) (F.Tup (slotTail w) × Ya) ℂ} (hM : FirstOpened w M g)
    {A : Matrix (F.Tup (CodeFamily.tailSort w)) (F.Tup (CodeFamily.tailSort w)) ℂ}
    (hA : (A ⊗ₖ (1 : Matrix Yb Yb ℂ)) * g = g * (A ⊗ₖ (1 : Matrix Ya Ya ℂ))) :
    (F.headKron w A ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M = M * (F.headKron w A ⊗ₖ (1 : Matrix Ya Ya ℂ)) := by
  have h1 := hM.mul (firstOpened_headKron (Y := Yb) A)
  have h2 := (firstOpened_headKron (Y := Ya) A).mul hM
  rw [hA] at h1
  ext ⟨x, y⟩ ⟨x', y'⟩
  have e1 := h1 (x 0) (Fin.tail x) y (x' 0) (Fin.tail x') y'
  have e2 := h2 (x 0) (Fin.tail x) y (x' 0) (Fin.tail x') y'
  rw [Fin.cons_self_tail, Fin.cons_self_tail] at e1 e2
  rw [e1, e2]

end HeadKron

/-! ### The relation with two exchanges -/

/-- **An expression in cell matrices and two exchanges, with the exchanges erased in the four ways**: generated by the
cell matrices (opened by the slots before the last two and regular), the quadruples `(S₁ ⊗ 1, 1, S₁ ⊗ 1, 1)` and
`(S₂ ⊗ 1, S₂ ⊗ 1, 1, 1)`, products, adjoints and differences. -/
inductive CellRelated₂ {m : ℕ} (w : Fin (m + 2) → σ) (S₁ S₂ : Matrix (F.Tup w) (F.Tup w) ℂ) :
    {Ya Yb : Type} → [Fintype Ya] → [DecidableEq Ya] → [Fintype Yb] → [DecidableEq Yb] →
    (M M₁ M₂ M₁₂ : Matrix (F.Tup w × Yb) (F.Tup w × Ya) ℂ) → Prop
  | cell {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]
      {M : Matrix (F.Tup w × Yb) (F.Tup w × Ya) ℂ}
      {f : Matrix (F.Tup (lastTwo w) × Yb) (F.Tup (lastTwo w) × Ya) ℂ} :
      PairOpened w M f → RegularMat w M → CellRelated₂ w S₁ S₂ M M M M
  | exch₁ (Y : Type) [Fintype Y] [DecidableEq Y] : CellRelated₂ w S₁ S₂ (S₁ ⊗ₖ (1 : Matrix Y Y ℂ)) 1
      (S₁ ⊗ₖ (1 : Matrix Y Y ℂ)) 1
  | exch₂ (Y : Type) [Fintype Y] [DecidableEq Y] : CellRelated₂ w S₁ S₂ (S₂ ⊗ₖ (1 : Matrix Y Y ℂ))
      (S₂ ⊗ₖ (1 : Matrix Y Y ℂ)) 1 1
  | mul {Ya Yb Yc : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb] [Fintype Yc]
      [DecidableEq Yc] {M M₁ M₂ M₁₂ : Matrix (F.Tup w × Yb) (F.Tup w × Ya) ℂ}
      {N N₁ N₂ N₁₂ : Matrix (F.Tup w × Yc) (F.Tup w × Yb) ℂ} :
      CellRelated₂ w S₁ S₂ M M₁ M₂ M₁₂ → CellRelated₂ w S₁ S₂ N N₁ N₂ N₁₂ →
        CellRelated₂ w S₁ S₂ (N * M) (N₁ * M₁) (N₂ * M₂) (N₁₂ * M₁₂)
  | adjoint {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]
      {M M₁ M₂ M₁₂ : Matrix (F.Tup w × Yb) (F.Tup w × Ya) ℂ} :
      CellRelated₂ w S₁ S₂ M M₁ M₂ M₁₂ → CellRelated₂ w S₁ S₂ Mᴴ M₁ᴴ M₂ᴴ M₁₂ᴴ
  | sub {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]
      {M M₁ M₂ M₁₂ N N₁ N₂ N₁₂ : Matrix (F.Tup w × Yb) (F.Tup w × Ya) ℂ} :
      CellRelated₂ w S₁ S₂ M M₁ M₂ M₁₂ → CellRelated₂ w S₁ S₂ N N₁ N₂ N₁₂ →
        CellRelated₂ w S₁ S₂ (M - N) (M₁ - N₁) (M₂ - N₂) (M₁₂ - N₁₂)

namespace CellRelated₂

variable {m : ℕ} {w : Fin (m + 2) → σ} {S₁ S₂ : Matrix (F.Tup w) (F.Tup w) ℂ}
  {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]

/-- **Erasing the first exchange leaves the relation of the second.** -/
theorem erase₁ {M M₁ M₂ M₁₂ : Matrix (F.Tup w × Yb) (F.Tup w × Ya) ℂ} (h : CellRelated₂ w S₁ S₂ M M₁ M₂ M₁₂) :
    CellRelated w S₂ M₁ M₁₂ := by
  induction h with
  | cell hM hreg => exact .cell hM hreg
  | exch₁ Y => exact .cell (pairOpened_one w) regularMat_one
  | exch₂ Y => exact .exch Y
  | mul _ _ hM hN => exact .mul hM hN
  | adjoint _ hM => exact .adjoint hM
  | sub _ _ hM hN => exact .sub hM hN

/-- **Erasing the second exchange leaves the relation of the first.** -/
theorem erase₂ {M M₁ M₂ M₁₂ : Matrix (F.Tup w × Yb) (F.Tup w × Ya) ℂ} (h : CellRelated₂ w S₁ S₂ M M₁ M₂ M₁₂) :
    CellRelated w S₁ M₂ M₁₂ := by
  induction h with
  | cell hM hreg => exact .cell hM hreg
  | exch₁ Y => exact .exch Y
  | exch₂ Y => exact .cell (pairOpened_one w) regularMat_one
  | mul _ _ hM hN => exact .mul hM hN
  | adjoint _ hM => exact .adjoint hM
  | sub _ _ hM hN => exact .sub hM hN

/-- **The two exchanges play symmetric roles.** -/
theorem symm {M M₁ M₂ M₁₂ : Matrix (F.Tup w × Yb) (F.Tup w × Ya) ℂ} (h : CellRelated₂ w S₁ S₂ M M₁ M₂ M₁₂) :
    CellRelated₂ w S₂ S₁ M M₂ M₁ M₁₂ := by
  induction h with
  | cell hM hreg => exact .cell hM hreg
  | exch₁ Y => exact .exch₂ Y
  | exch₂ Y => exact .exch₁ Y
  | mul _ _ hM hN => exact .mul hM hN
  | adjoint _ hM => exact .adjoint hM
  | sub _ _ hM hN => exact .sub hM hN

/-- **A test fixed by the first exchange, commuting with the second and with the cell matrices, slides through the
expression, deleting the first exchange.** -/
theorem slide {f : Matrix (F.Tup w) (F.Tup w) ℂ} (hf : fᴴ = f)
    (hcell : ∀ {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]
      {M : Matrix (F.Tup w × Yb) (F.Tup w × Ya) ℂ} {g : Matrix (F.Tup (lastTwo w) × Yb) (F.Tup (lastTwo w) × Ya) ℂ},
      PairOpened w M g → RegularMat w M → (f ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M = M * (f ⊗ₖ (1 : Matrix Ya Ya ℂ)))
    (h₁ : S₁ * f = f) (h₁' : f * S₁ = f) (h₂ : S₂ * f = f * S₂)
    {M M₁ M₂ M₁₂ : Matrix (F.Tup w × Yb) (F.Tup w × Ya) ℂ} (h : CellRelated₂ w S₁ S₂ M M₁ M₂ M₁₂) :
    (f ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M = M * (f ⊗ₖ (1 : Matrix Ya Ya ℂ)) ∧
      (f ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M₁ = M₁ * (f ⊗ₖ (1 : Matrix Ya Ya ℂ)) ∧
      (f ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M = (f ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M₁ := by
  induction h with
  | cell hM hreg =>
    have c := hcell hM hreg
    exact ⟨c, c, rfl⟩
  | exch₁ Y =>
    refine ⟨?_, ?_, ?_⟩
    · rw [← mul_kronecker_mul, ← mul_kronecker_mul, h₁, h₁']
    · rw [Matrix.mul_one, Matrix.one_mul]
    · rw [← mul_kronecker_mul, h₁', Matrix.one_mul, Matrix.mul_one]
  | exch₂ Y =>
    have c : (f ⊗ₖ (1 : Matrix Y Y ℂ)) * (S₂ ⊗ₖ (1 : Matrix Y Y ℂ)) =
        (S₂ ⊗ₖ (1 : Matrix Y Y ℂ)) * (f ⊗ₖ (1 : Matrix Y Y ℂ)) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, h₂]
    exact ⟨c, c, rfl⟩
  | mul _ _ hM hN =>
    obtain ⟨cM, cM₁, eM⟩ := hM
    obtain ⟨cN, cN₁, eN⟩ := hN
    refine ⟨?_, ?_, ?_⟩
    · rw [← Matrix.mul_assoc, cN, Matrix.mul_assoc, cM, ← Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc, cN₁, Matrix.mul_assoc, cM₁, ← Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc, cN, Matrix.mul_assoc, eM, ← Matrix.mul_assoc, ← cN, eN, Matrix.mul_assoc]
  | adjoint _ hM =>
    obtain ⟨cM, cM₁, eM⟩ := hM
    have dM := congrArg conjTranspose cM
    have dM₁ := congrArg conjTranspose cM₁
    have dE := congrArg conjTranspose eM
    simp only [conjTranspose_mul, conjTranspose_kronecker, hf, conjTranspose_one] at dM dM₁ dE
    refine ⟨dM.symm, dM₁.symm, ?_⟩
    rw [← dM, dE, dM₁]
  | sub _ _ hM hN =>
    obtain ⟨cM, cM₁, eM⟩ := hM
    obtain ⟨cN, cN₁, eN⟩ := hN
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.mul_sub, Matrix.sub_mul, cM, cN]
    · rw [Matrix.mul_sub, Matrix.sub_mul, cM₁, cN₁]
    · rw [Matrix.mul_sub, Matrix.mul_sub, eM, eN]

end CellRelated₂

/-! ### Changes of the order of the slots and the forgetting of the first slot -/

section Conj

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (U : Matrix α β ℂ)
  {Ya Yb Yc : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb] [Fintype Yc] [DecidableEq Yc]

/-- Conjugating `S ⊗ₖ 1` by `U ⊗ₖ 1` gives `(U * S * Uᴴ) ⊗ₖ 1`. -/
theorem conjKron_kron (S : Matrix β β ℂ) :
    (U ⊗ₖ (1 : Matrix Yb Yb ℂ)) * (S ⊗ₖ (1 : Matrix Yb Yb ℂ)) * (Uᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ)) =
      (U * S * Uᴴ) ⊗ₖ (1 : Matrix Yb Yb ℂ) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]

/-- Conjugating the identity by a coisometry tensored with the identity gives the identity. -/
theorem conjKron_one (hco : U * Uᴴ = 1) :
    (U ⊗ₖ (1 : Matrix Yb Yb ℂ)) * (1 : Matrix (β × Yb) (β × Yb) ℂ) * (Uᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ)) = 1 := by
  rw [Matrix.mul_one, ← mul_kronecker_mul, hco, Matrix.one_mul, one_kronecker_one]

/-- Conjugation by an isometry tensored with the identity is multiplicative. -/
theorem conjKron_mul (hiso : Uᴴ * U = 1) (N : Matrix (β × Yc) (β × Yb) ℂ) (M : Matrix (β × Yb) (β × Ya) ℂ) :
    (U ⊗ₖ (1 : Matrix Yc Yc ℂ)) * (N * M) * (Uᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ)) =
      ((U ⊗ₖ (1 : Matrix Yc Yc ℂ)) * N * (Uᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ))) *
        ((U ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M * (Uᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ))) := by
  have e : (Uᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ)) * (U ⊗ₖ (1 : Matrix Yb Yb ℂ)) = 1 := by
    rw [← mul_kronecker_mul, hiso, Matrix.one_mul, one_kronecker_one]
  calc _ = (U ⊗ₖ (1 : Matrix Yc Yc ℂ)) * N * ((Uᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ)) * (U ⊗ₖ (1 : Matrix Yb Yb ℂ))) * M *
        (Uᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ)) := by rw [e, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Conjugation commutes with adjoints. -/
theorem conjKron_adjoint (M : Matrix (β × Yb) (β × Ya) ℂ) :
    (U ⊗ₖ (1 : Matrix Ya Ya ℂ)) * Mᴴ * (Uᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ)) =
      ((U ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M * (Uᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ)))ᴴ := by
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

/-- Conjugation is additive on differences. -/
theorem conjKron_sub (M N : Matrix (β × Yb) (β × Ya) ℂ) :
    (U ⊗ₖ (1 : Matrix Yb Yb ℂ)) * (M - N) * (Uᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ)) =
      (U ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M * (Uᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ)) -
        (U ⊗ₖ (1 : Matrix Yb Yb ℂ)) * N * (Uᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ)) := by
  rw [Matrix.mul_sub, Matrix.sub_mul]

/-- Conjugation by an isometry tensored with the identity can be undone. -/
theorem conjKron_cancel (hiso : Uᴴ * U = 1) (M : Matrix (β × Yb) (β × Ya) ℂ) :
    (Uᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ)) * ((U ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M * (Uᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ))) *
      (U ⊗ₖ (1 : Matrix Ya Ya ℂ)) = M := by
  have eb : (Uᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ)) * (U ⊗ₖ (1 : Matrix Yb Yb ℂ)) = 1 := by
    rw [← mul_kronecker_mul, hiso, Matrix.one_mul, one_kronecker_one]
  have ea : (Uᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ)) * (U ⊗ₖ (1 : Matrix Ya Ya ℂ)) = 1 := by
    rw [← mul_kronecker_mul, hiso, Matrix.one_mul, one_kronecker_one]
  calc _ = ((Uᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ)) * (U ⊗ₖ (1 : Matrix Yb Yb ℂ))) * M *
        ((Uᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ)) * (U ⊗ₖ (1 : Matrix Ya Ya ℂ))) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [eb, ea, Matrix.one_mul, Matrix.mul_one]

/-- Conjugation carries matrices commuting with `Q ⊗ 1` to matrices commuting with `Q' ⊗ 1`. -/
theorem conjKron_regular {Q : Matrix β β ℂ} {Q' : Matrix α α ℂ} (hUQ : U * Q = Q' * U) (hQ : Qᴴ = Q)
    (hQ' : Q'ᴴ = Q') {M : Matrix (β × Yb) (β × Ya) ℂ}
    (hM : (Q ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M = M * (Q ⊗ₖ (1 : Matrix Ya Ya ℂ))) :
    (Q' ⊗ₖ (1 : Matrix Yb Yb ℂ)) * ((U ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M * (Uᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ))) =
      ((U ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M * (Uᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ))) * (Q' ⊗ₖ (1 : Matrix Ya Ya ℂ)) := by
  have hQU : Q * Uᴴ = Uᴴ * Q' := by
    have e := congrArg conjTranspose hUQ
    rwa [conjTranspose_mul, conjTranspose_mul, hQ, hQ'] at e
  have h1 : (Q' ⊗ₖ (1 : Matrix Yb Yb ℂ)) * (U ⊗ₖ (1 : Matrix Yb Yb ℂ)) =
      (U ⊗ₖ (1 : Matrix Yb Yb ℂ)) * (Q ⊗ₖ (1 : Matrix Yb Yb ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hUQ]
  have h2 : (Q ⊗ₖ (1 : Matrix Ya Ya ℂ)) * (Uᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ)) =
      (Uᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ)) * (Q' ⊗ₖ (1 : Matrix Ya Ya ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hQU]
  calc _ = ((Q' ⊗ₖ (1 : Matrix Yb Yb ℂ)) * (U ⊗ₖ (1 : Matrix Yb Yb ℂ))) * M * (Uᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ)) := by
        simp only [Matrix.mul_assoc]
    _ = (U ⊗ₖ (1 : Matrix Yb Yb ℂ)) * ((Q ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M) * (Uᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ)) := by
        rw [h1]; simp only [Matrix.mul_assoc]
    _ = (U ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M * ((Q ⊗ₖ (1 : Matrix Ya Ya ℂ)) * (Uᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ))) := by
        rw [hM]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [h2]; simp only [Matrix.mul_assoc]

/-- Conjugation carries matrices killed by `Q ⊗ 1` to matrices killed by `Q' ⊗ 1`. -/
theorem conjKron_regular_zero {Q : Matrix β β ℂ} {Q' : Matrix α α ℂ} (hUQ : U * Q = Q' * U)
    {M : Matrix (β × Yb) (β × Ya) ℂ} (hM : (Q ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M = 0) :
    (Q' ⊗ₖ (1 : Matrix Yb Yb ℂ)) * ((U ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M * (Uᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ))) = 0 := by
  have h1 : (Q' ⊗ₖ (1 : Matrix Yb Yb ℂ)) * (U ⊗ₖ (1 : Matrix Yb Yb ℂ)) =
      (U ⊗ₖ (1 : Matrix Yb Yb ℂ)) * (Q ⊗ₖ (1 : Matrix Yb Yb ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hUQ]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.mul_assoc (U ⊗ₖ (1 : Matrix Yb Yb ℂ)), hM,
    Matrix.mul_zero, Matrix.zero_mul]

end Conj

namespace CellRelated₂

variable {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]

/-- **The relation under a change of the order of the slots** that keeps the matrices opened by the slots before the
last two: conjugation carries cell matrices to cell matrices and each exchange to its conjugate. -/
theorem conj {m : ℕ} {w w' : Fin (m + 2) → σ} {U : Matrix (F.Tup w') (F.Tup w) ℂ} (hiso : Uᴴ * U = 1)
    (hco : U * Uᴴ = 1) (hreg : U * F.regularProjectionOn w = F.regularProjectionOn w' * U)
    (hpo : ∀ {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]
      {M : Matrix (F.Tup w × Yb) (F.Tup w × Ya) ℂ} {f : Matrix (F.Tup (lastTwo w) × Yb) (F.Tup (lastTwo w) × Ya) ℂ},
      PairOpened w M f → ∃ f', PairOpened w' ((U ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M * (Uᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ))) f')
    {S₁ S₂ : Matrix (F.Tup w) (F.Tup w) ℂ} {M M₁ M₂ M₁₂ : Matrix (F.Tup w × Yb) (F.Tup w × Ya) ℂ}
    (h : CellRelated₂ w S₁ S₂ M M₁ M₂ M₁₂) :
    CellRelated₂ w' (U * S₁ * Uᴴ) (U * S₂ * Uᴴ)
      ((U ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M * (Uᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ)))
      ((U ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M₁ * (Uᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ)))
      ((U ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M₂ * (Uᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ)))
      ((U ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M₁₂ * (Uᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ))) := by
  induction h with
  | cell hM hregM =>
    obtain ⟨f', hf'⟩ := hpo hM
    exact .cell hf' (conjKron_regular _ hreg (F.regularProjectionOn_conjTranspose w)
      (F.regularProjectionOn_conjTranspose w') hregM)
  | exch₁ Y =>
    rw [conjKron_kron, conjKron_one _ hco]
    exact .exch₁ Y
  | exch₂ Y =>
    rw [conjKron_kron, conjKron_one _ hco]
    exact .exch₂ Y
  | mul _ _ hM hN =>
    rw [conjKron_mul _ hiso, conjKron_mul _ hiso, conjKron_mul _ hiso, conjKron_mul _ hiso]
    exact .mul hM hN
  | adjoint _ hM =>
    rw [conjKron_adjoint, conjKron_adjoint, conjKron_adjoint, conjKron_adjoint]
    exact .adjoint hM
  | sub _ _ hM hN =>
    rw [conjKron_sub, conjKron_sub, conjKron_sub, conjKron_sub]
    exact .sub hM hN

/-- **Forgetting the first slot** when both exchanges are the identity on it. -/
theorem peel {m : ℕ} {w : Fin ((m + 1) + 2) → σ} (hcard : F.slotCount w (w 0) ≤ Fintype.card (F.X (w 0)))
    {S₁ S₂ : Matrix (F.Tup (slotTail w)) (F.Tup (slotTail w)) ℂ} {M M₁ M₂ M₁₂ : Matrix (F.Tup w × Yb) (F.Tup w × Ya) ℂ}
    (h : CellRelated₂ w (F.headKron w S₁) (F.headKron w S₂) M M₁ M₂ M₁₂) :
    ∃ g g₁ g₂ g₁₂, FirstOpened w M g ∧ FirstOpened w M₁ g₁ ∧ FirstOpened w M₂ g₂ ∧ FirstOpened w M₁₂ g₁₂ ∧
      CellRelated₂ (slotTail w) S₁ S₂ g g₁ g₂ g₁₂ := by
  induction h with
  | cell hM hreg =>
    obtain ⟨g, hg, hgf⟩ := hM
    exact ⟨g, g, g, g, hg, hg, hg, hg, .cell hgf (hg.regularMat hcard hreg)⟩
  | exch₁ Y => exact ⟨_, 1, _, 1, firstOpened_headKron S₁, firstOpened_one, firstOpened_headKron S₁,
      firstOpened_one, .exch₁ Y⟩
  | exch₂ Y => exact ⟨_, _, 1, 1, firstOpened_headKron S₂, firstOpened_headKron S₂, firstOpened_one,
      firstOpened_one, .exch₂ Y⟩
  | mul _ _ hM hN =>
    obtain ⟨g, g₁, g₂, g₁₂, hg, hg₁, hg₂, hg₁₂, hr⟩ := hM
    obtain ⟨k, k₁, k₂, k₁₂, hk, hk₁, hk₂, hk₁₂, hr'⟩ := hN
    exact ⟨_, _, _, _, hg.mul hk, hg₁.mul hk₁, hg₂.mul hk₂, hg₁₂.mul hk₁₂, .mul hr hr'⟩
  | adjoint _ hM =>
    obtain ⟨g, g₁, g₂, g₁₂, hg, hg₁, hg₂, hg₁₂, hr⟩ := hM
    exact ⟨_, _, _, _, hg.adjoint, hg₁.adjoint, hg₂.adjoint, hg₁₂.adjoint, .adjoint hr⟩
  | sub _ _ hM hN =>
    obtain ⟨g, g₁, g₂, g₁₂, hg, hg₁, hg₂, hg₁₂, hr⟩ := hM
    obtain ⟨k, k₁, k₂, k₁₂, hk, hk₁, hk₂, hk₁₂, hr'⟩ := hN
    exact ⟨_, _, _, _, hg.sub hk, hg₁.sub hk₁, hg₂.sub hk₂, hg₁₂.sub hk₁₂, .sub hr hr'⟩

end CellRelated₂

/-! ### Four slots -/

namespace CellRelated₂

variable {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]

private theorem kron_one_sub {α : Type} (A B : Matrix α α ℂ) :
    (A - B) ⊗ₖ (1 : Matrix Yb Yb ℂ) = A ⊗ₖ (1 : Matrix Yb Yb ℂ) - B ⊗ₖ (1 : Matrix Yb Yb ℂ) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [kroneckerMap_apply, Matrix.sub_apply, sub_mul]

/-- **The reflection on four slots `b₁ b₂ C`**: with `S₁` the exchange of slot `0` with `a₁ + 1` and `S₂` that of slot
`1` with `a₂ + 2`, the regular projection is `(1 − e₂)(1 − e₁)`; the test `e₂` slides through the expression deleting
`S₂`, the test `(1 − e₂) e₁ = 1 − Q − e₂` deleting `S₁`, and `G = Q G + e₂ G + (1 − e₂) e₁ G` vanishes. -/
theorem eq_zero_base {w : Fin ((1 + 1) + 2) → σ} (hcard : ∀ s, F.slotCount w s ≤ Fintype.card (F.X s))
    (hA : lastTwo w 0 ≠ lastTwo w 1) {a₁ : Fin (1 + 2)} {a₂ : Fin (0 + 2)} (ha₁0 : a₁ ≠ 0)
    (ha₁ : w a₁.succ = w 0) (ha₂ : w a₂.succ.succ = w 1) (h01 : w 0 ≠ w 1)
    {G G₁ G₂ G₁₂ : Matrix (F.Tup w × Yb) (F.Tup w × Ya) ℂ}
    (h : CellRelated₂ w (F.swapExchange w 0 a₁.succ) (F.swapExchange w 1 a₂.succ.succ) G G₁ G₂ G₁₂)
    (hQ : (F.regularProjectionOn w ⊗ₖ (1 : Matrix Yb Yb ℂ)) * G = 0) (hG₁ : G₁ = 0) (hG₂ : G₂ = 0) : G = 0 := by
  have hC : CodeFamily.tailSort w 1 ≠ CodeFamily.tailSort w 2 := hA
  set e₁ := F.headTest w a₁ with he₁def
  set e₂ := F.headKron w (F.headTest (CodeFamily.tailSort w) a₂) with he₂def
  set Q := F.regularProjectionOn w with hQdef
  have hQt : F.regularProjectionOn (CodeFamily.tailSort w) = 1 - F.headTest (CodeFamily.tailSort w) a₂ :=
    F.regularProjectionOn_three (CodeFamily.tailSort w) a₂ ha₂ hC
  have hsum : ∑ j, F.headTest w j = e₁ := by
    rw [Finset.sum_eq_single a₁ ?_ (fun h => absurd (Finset.mem_univ _) h)]
    intro j _ hj
    refine F.headTest_eq_zero w j fun e => ?_
    fin_cases j <;> fin_cases a₁
    all_goals first
      | exact absurd rfl hj
      | exact absurd rfl ha₁0
      | exact h01 e
      | exact hC (e.symm.trans ha₁.symm)
      | exact hC (ha₁.trans e)
  have hQw : Q = (1 - e₂) * (1 - e₁) := by
    rw [hQdef, F.regularProjectionOn_succ w, hQt, headKron_sub, F.headKron_one, hsum]
  have hf₁ : 1 - Q - e₂ = (1 - e₂) * e₁ := by rw [hQw]; noncomm_ring
  have hQh : Qᴴ = Q := F.regularProjectionOn_conjTranspose w
  have he₁h : e₁ᴴ = e₁ := F.headTest_conjTranspose w a₁
  have he₂h : e₂ᴴ = e₂ := by
    rw [he₂def, headKron_conjTranspose, F.headTest_conjTranspose]
  have hS₂ : F.swapExchange w 1 a₂.succ.succ =
      F.headKron w (F.swapExchange (CodeFamily.tailSort w) 0 a₂.succ) := by
    rw [← F.swapExchange_succ w 0 a₂.succ, Fin.succ_zero_eq_one]
  have hS₁e₁ : F.swapExchange w 0 a₁.succ * e₁ = e₁ := F.swapExchange_mul_headTest w a₁
  have he₁S₁ : e₁ * F.swapExchange w 0 a₁.succ = e₁ := F.headTest_mul_swapExchange w a₁
  have hS₂e₂ : F.swapExchange w 1 a₂.succ.succ * e₂ = e₂ := by
    rw [hS₂, he₂def, ← headKron_mul, F.swapExchange_mul_headTest]
  have he₂S₂ : e₂ * F.swapExchange w 1 a₂.succ.succ = e₂ := by
    rw [hS₂, he₂def, ← headKron_mul, F.headTest_mul_swapExchange]
  have hne1 : (1 : Fin ((1 + 1) + 2)) ≠ 0 := by decide
  have hne2 : (1 : Fin ((1 + 1) + 2)) ≠ a₁.succ := fun e => h01 (ha₁.symm.trans (congrArg w e.symm))
  have hne3 : a₂.succ.succ ≠ 0 := Fin.succ_ne_zero _
  have hne4 : a₂.succ.succ ≠ a₁.succ := fun e => h01 (ha₁.symm.trans ((congrArg w e).symm.trans ha₂))
  have hS₁e₂ : F.swapExchange w 0 a₁.succ * e₂ = e₂ * F.swapExchange w 0 a₁.succ := by
    rw [he₂def, headKron_headTest]
    exact swapExchange_sectorTest_comm w ha₁.symm hne1 hne2 hne3 hne4
  have hS₂Q := swapExchange_regular (F := F) w 1 a₂.succ.succ
  have hcell₂ : ∀ {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]
      {M : Matrix (F.Tup w × Yb) (F.Tup w × Ya) ℂ} {g : Matrix (F.Tup (lastTwo w) × Yb) (F.Tup (lastTwo w) × Ya) ℂ},
      PairOpened w M g → RegularMat w M → (e₂ ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M = M * (e₂ ⊗ₖ (1 : Matrix Ya Ya ℂ)) := by
    intro Ya Yb _ _ _ _ M g hM hreg
    obtain ⟨g', hg', -⟩ := hM
    have hr := hg'.regularMat (hcard _) hreg
    unfold RegularMat at hr
    rw [hQt, kron_one_sub, kron_one_sub, one_kronecker_one, one_kronecker_one, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one] at hr
    exact hg'.headKron_comm w (sub_right_injective hr)
  have hcell₁ : ∀ {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]
      {M : Matrix (F.Tup w × Yb) (F.Tup w × Ya) ℂ} {g : Matrix (F.Tup (lastTwo w) × Yb) (F.Tup (lastTwo w) × Ya) ℂ},
      PairOpened w M g → RegularMat w M →
        ((1 - Q - e₂) ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M = M * ((1 - Q - e₂) ⊗ₖ (1 : Matrix Ya Ya ℂ)) := by
    intro Ya Yb _ _ _ _ M g hM hreg
    have c₂ := hcell₂ hM hreg
    unfold RegularMat at hreg
    rw [kron_one_sub, kron_one_sub, kron_one_sub, kron_one_sub, one_kronecker_one, one_kronecker_one,
      Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hreg, c₂]
  -- the test `e₂` deletes `S₂`
  obtain ⟨-, -, e2⟩ := h.symm.slide he₂h hcell₂ hS₂e₂ he₂S₂ hS₁e₂
  -- the test `1 − Q − e₂` deletes `S₁`
  have hf₁h : (1 - Q - e₂)ᴴ = 1 - Q - e₂ := by
    rw [conjTranspose_sub, conjTranspose_sub, conjTranspose_one, hQh, he₂h]
  have hS₁c : F.swapExchange w 0 a₁.succ * (1 - e₂) = (1 - e₂) * F.swapExchange w 0 a₁.succ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hS₁e₂]
  have h₁ : F.swapExchange w 0 a₁.succ * (1 - Q - e₂) = 1 - Q - e₂ := by
    rw [hf₁, ← Matrix.mul_assoc, hS₁c, Matrix.mul_assoc, hS₁e₁]
  have h₁' : (1 - Q - e₂) * F.swapExchange w 0 a₁.succ = 1 - Q - e₂ := by
    rw [hf₁, Matrix.mul_assoc, he₁S₁]
  have h₂ : F.swapExchange w 1 a₂.succ.succ * (1 - Q - e₂) = (1 - Q - e₂) * F.swapExchange w 1 a₂.succ.succ := by
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hS₂Q,
      hS₂e₂, he₂S₂]
  obtain ⟨-, -, e1⟩ := h.slide hf₁h hcell₁ h₁ h₁' h₂
  have hdec : (1 : Matrix (F.Tup w × Yb) (F.Tup w × Yb) ℂ) =
      Q ⊗ₖ (1 : Matrix Yb Yb ℂ) + e₂ ⊗ₖ (1 : Matrix Yb Yb ℂ) + (1 - Q - e₂) ⊗ₖ (1 : Matrix Yb Yb ℂ) := by
    rw [kron_one_sub, kron_one_sub, one_kronecker_one]
    abel
  calc G = 1 * G := (Matrix.one_mul G).symm
    _ = 0 := by
        rw [hdec, Matrix.add_mul, Matrix.add_mul, hQ, e2, e1, hG₁, hG₂, Matrix.mul_zero, Matrix.mul_zero,
          zero_add, add_zero]

end CellRelated₂

/-! ### The recursion on the slots before the last two -/

/-- The slots of each sort are counted the same in two orders of the sort list. -/
theorem slotCount_order {N : ℕ} {w w' : Fin N → σ} {π : Perm (Fin N)} (hw : ∀ i, w' i = w (π⁻¹ i)) (s : σ) :
    F.slotCount w' s = F.slotCount w s := by
  change (Finset.univ.filter fun i => w' i = s).card = (Finset.univ.filter fun i => w i = s).card
  refine Finset.card_equiv π⁻¹ fun i => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hw]

variable (F) in
/-- **The statement of the reflection through two exchanges** on frames with `m` slots before the last two. -/
def Reflect₂ (m : ℕ) : Prop :=
  ∀ {w : Fin (m + 2) → σ} {b₁ a₁ b₂ a₂ : Fin (m + 2)} {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb]
    [DecidableEq Yb], (∀ s, F.slotCount w s ≤ Fintype.card (F.X s)) → lastTwo w 0 ≠ lastTwo w 1 →
    (b₁ : ℕ) < m → (b₂ : ℕ) < m → m ≤ (a₁ : ℕ) → m ≤ (a₂ : ℕ) → w a₁ = w b₁ → w a₂ = w b₂ → w b₁ ≠ w b₂ →
    ∀ {G G₁ G₂ G₁₂ : Matrix (F.Tup w × Yb) (F.Tup w × Ya) ℂ},
      CellRelated₂ w (F.swapExchange w b₁ a₁) (F.swapExchange w b₂ a₂) G G₁ G₂ G₁₂ →
      (F.regularProjectionOn w ⊗ₖ (1 : Matrix Yb Yb ℂ)) * G = 0 →
      (F.regularProjectionOn w ⊗ₖ (1 : Matrix Yb Yb ℂ)) * G₁ = 0 →
      (F.regularProjectionOn w ⊗ₖ (1 : Matrix Yb Yb ℂ)) * G₂ = 0 →
      (F.regularProjectionOn w ⊗ₖ (1 : Matrix Yb Yb ℂ)) * G₁₂ = 0 → G = 0

namespace CellRelated₂

variable {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]

private theorem eq_succ_pred {N : ℕ} {b : Fin (N + 1)} (hb : b ≠ 0) : ∃ b' : Fin N, b = b'.succ :=
  ⟨b.pred hb, (Fin.succ_pred b hb).symm⟩

/-- **The step forgetting a first slot that is neither of the two exchanged slots before the last two.** -/
theorem reflect₂_peel {k : ℕ} (IH : Reflect₂ F (k + 2)) {w : Fin ((k + 3) + 2) → σ} {b₁ a₁ b₂ a₂ : Fin ((k + 3) + 2)}
    (hcard : ∀ s, F.slotCount w s ≤ Fintype.card (F.X s)) (hA : lastTwo w 0 ≠ lastTwo w 1)
    (hb₁ : (b₁ : ℕ) < k + 3) (hb₂ : (b₂ : ℕ) < k + 3) (ha₁ : k + 3 ≤ (a₁ : ℕ)) (ha₂ : k + 3 ≤ (a₂ : ℕ))
    (hw₁ : w a₁ = w b₁) (hw₂ : w a₂ = w b₂) (hne : w b₁ ≠ w b₂) (hb₁0 : b₁ ≠ 0) (hb₂0 : b₂ ≠ 0)
    {G G₁ G₂ G₁₂ : Matrix (F.Tup w × Yb) (F.Tup w × Ya) ℂ}
    (h : CellRelated₂ w (F.swapExchange w b₁ a₁) (F.swapExchange w b₂ a₂) G G₁ G₂ G₁₂)
    (hQ : (F.regularProjectionOn w ⊗ₖ (1 : Matrix Yb Yb ℂ)) * G = 0)
    (hQ₁ : (F.regularProjectionOn w ⊗ₖ (1 : Matrix Yb Yb ℂ)) * G₁ = 0)
    (hQ₂ : (F.regularProjectionOn w ⊗ₖ (1 : Matrix Yb Yb ℂ)) * G₂ = 0)
    (hQ₁₂ : (F.regularProjectionOn w ⊗ₖ (1 : Matrix Yb Yb ℂ)) * G₁₂ = 0) : G = 0 := by
  obtain ⟨b₁', rfl⟩ := eq_succ_pred hb₁0
  obtain ⟨b₂', rfl⟩ := eq_succ_pred hb₂0
  obtain ⟨a₁', rfl⟩ := eq_succ_pred (b := a₁) (fun e => by rw [e, Fin.val_zero] at ha₁; omega)
  obtain ⟨a₂', rfl⟩ := eq_succ_pred (b := a₂) (fun e => by rw [e, Fin.val_zero] at ha₂; omega)
  rw [F.swapExchange_succ w b₁' a₁', F.swapExchange_succ w b₂' a₂'] at h
  obtain ⟨g, g₁, g₂, g₁₂, hg, hg₁, hg₂, hg₁₂, hr⟩ := h.peel (hcard _)
  rw [Fin.val_succ] at hb₁ hb₂ ha₁ ha₂
  have hg0 : g = 0 := IH (w := slotTail w) (b₁ := b₁') (a₁ := a₁') (b₂ := b₂') (a₂ := a₂')
    (fun s => (slotCount_tail_le (F := F) w s).trans (hcard s)) hA (by omega) (by omega) (by omega) (by omega)
    hw₁ hw₂ hne hr (hg.regular_eq_zero (hcard _) hQ) (hg₁.regular_eq_zero (hcard _) hQ₁)
    (hg₂.regular_eq_zero (hcard _) hQ₂) (hg₁₂.regular_eq_zero (hcard _) hQ₁₂)
  subst hg0
  exact FirstOpened.eq_zero_of_zero hg

/-- **The step exchanging the first two slots** when the first is the first exchanged slot and the second is not the
other: the first slot becomes an unexchanged slot and is forgotten. -/
theorem reflect₂_front_ne {k : ℕ} (IH : Reflect₂ F (k + 2)) {w : Fin ((k + 3) + 2) → σ}
    {a₁ b₂ a₂ : Fin ((k + 3) + 2)}
    (hcard : ∀ s, F.slotCount w s ≤ Fintype.card (F.X s)) (hA : lastTwo w 0 ≠ lastTwo w 1)
    (hb₂ : (b₂ : ℕ) < k + 3) (ha₁ : k + 3 ≤ (a₁ : ℕ)) (ha₂ : k + 3 ≤ (a₂ : ℕ))
    (hw₁ : w a₁ = w 0) (hw₂ : w a₂ = w b₂) (hne : w 0 ≠ w b₂) (hb₂1 : b₂ ≠ 1)
    {G G₁ G₂ G₁₂ : Matrix (F.Tup w × Yb) (F.Tup w × Ya) ℂ}
    (h : CellRelated₂ w (F.swapExchange w 0 a₁) (F.swapExchange w b₂ a₂) G G₁ G₂ G₁₂)
    (hQ : (F.regularProjectionOn w ⊗ₖ (1 : Matrix Yb Yb ℂ)) * G = 0)
    (hQ₁ : (F.regularProjectionOn w ⊗ₖ (1 : Matrix Yb Yb ℂ)) * G₁ = 0)
    (hQ₂ : (F.regularProjectionOn w ⊗ₖ (1 : Matrix Yb Yb ℂ)) * G₂ = 0)
    (hQ₁₂ : (F.regularProjectionOn w ⊗ₖ (1 : Matrix Yb Yb ℂ)) * G₁₂ = 0) : G = 0 := by
  have hb₂0 : b₂ ≠ 0 := fun e => hne (by rw [e])
  have ha₁0 : a₁ ≠ 0 := fun e => by rw [e, Fin.val_zero] at ha₁; omega
  have ha₁1 : a₁ ≠ 1 := fun e => by rw [e, Fin.val_one] at ha₁; omega
  have ha₂0 : a₂ ≠ 0 := fun e => by rw [e, Fin.val_zero] at ha₂; omega
  have ha₂1 : a₂ ≠ 1 := fun e => by rw [e, Fin.val_one] at ha₂; omega
  have hord := CodeFamily.frontSwap_order w
  have hord' : ∀ x, frontSwap w x = w (swap (0 : Fin ((k + 3) + 2)) 1 x) := fun x => by
    rw [hord x, swap_inv]
  have hc := h.conj (F.frontSwapMat_iso w) (F.frontSwapMat_coiso w) (F.frontSwapMat_regular w)
    (fun hM => ⟨_, PairOpened.frontSwap hM⟩)
  rw [F.frontSwapMat_exchange w ha₁0 ha₁1, CodeFamily.frontSwapMat_eq_orderMat,
    F.orderMat_exchange hord b₂ a₂, swap_apply_of_ne_of_ne hb₂0 hb₂1, swap_apply_of_ne_of_ne ha₂0 ha₂1,
    ← CodeFamily.frontSwapMat_eq_orderMat] at hc
  have hR := F.frontSwapMat_regular w
  have hG := reflect₂_peel IH (w := frontSwap w) (b₁ := 1) (a₁ := a₁) (b₂ := b₂) (a₂ := a₂)
    (fun s => (slotCount_frontSwap w s).le.trans (hcard s)) hA (by rw [Fin.val_one]; omega) hb₂ ha₁ ha₂
    (by rw [hord' a₁, hord' 1, swap_apply_of_ne_of_ne ha₁0 ha₁1, swap_apply_right]; exact hw₁)
    (by rw [hord' a₂, hord' b₂, swap_apply_of_ne_of_ne ha₂0 ha₂1, swap_apply_of_ne_of_ne hb₂0 hb₂1]; exact hw₂)
    (by rw [hord' 1, hord' b₂, swap_apply_right, swap_apply_of_ne_of_ne hb₂0 hb₂1]; exact hne)
    (fun e => by have := congrArg Fin.val e; rw [Fin.val_one, Fin.val_zero] at this; omega) hb₂0 hc
    (conjKron_regular_zero _ hR hQ) (conjKron_regular_zero _ hR hQ₁)
    (conjKron_regular_zero _ hR hQ₂) (conjKron_regular_zero _ hR hQ₁₂)
  rw [← conjKron_cancel _ (F.frontSwapMat_iso w) G, hG, Matrix.mul_zero, Matrix.zero_mul]

/-- **The step when the first two slots are the two exchanged slots before the last two**: the exchange of the second
and the third slot moves the second exchanged slot to the third place. -/
theorem reflect₂_front {k : ℕ} (IH : Reflect₂ F (k + 2)) {w : Fin ((k + 3) + 2) → σ}
    {a₁ b₂ a₂ : Fin ((k + 3) + 2)}
    (hcard : ∀ s, F.slotCount w s ≤ Fintype.card (F.X s)) (hA : lastTwo w 0 ≠ lastTwo w 1)
    (hb₂ : (b₂ : ℕ) < k + 3) (ha₁ : k + 3 ≤ (a₁ : ℕ)) (ha₂ : k + 3 ≤ (a₂ : ℕ))
    (hw₁ : w a₁ = w 0) (hw₂ : w a₂ = w b₂) (hne : w 0 ≠ w b₂)
    {G G₁ G₂ G₁₂ : Matrix (F.Tup w × Yb) (F.Tup w × Ya) ℂ}
    (h : CellRelated₂ w (F.swapExchange w 0 a₁) (F.swapExchange w b₂ a₂) G G₁ G₂ G₁₂)
    (hQ : (F.regularProjectionOn w ⊗ₖ (1 : Matrix Yb Yb ℂ)) * G = 0)
    (hQ₁ : (F.regularProjectionOn w ⊗ₖ (1 : Matrix Yb Yb ℂ)) * G₁ = 0)
    (hQ₂ : (F.regularProjectionOn w ⊗ₖ (1 : Matrix Yb Yb ℂ)) * G₂ = 0)
    (hQ₁₂ : (F.regularProjectionOn w ⊗ₖ (1 : Matrix Yb Yb ℂ)) * G₁₂ = 0) : G = 0 := by
  by_cases hb₂1 : b₂ = 1
  swap
  · exact reflect₂_front_ne IH hcard hA hb₂ ha₁ ha₂ hw₁ hw₂ hne hb₂1 h hQ hQ₁ hQ₂ hQ₁₂
  subst hb₂1
  have ha₁0 : a₁ ≠ 0 := fun e => by rw [e, Fin.val_zero] at ha₁; omega
  have ha₁1 : a₁ ≠ 1 := fun e => by rw [e, Fin.val_one] at ha₁; omega
  have ha₁2 : a₁ ≠ 2 := fun e => by rw [e, Fin.val_two] at ha₁; omega
  have ha₂1 : a₂ ≠ 1 := fun e => by rw [e, Fin.val_one] at ha₂; omega
  have ha₂2 : a₂ ≠ 2 := fun e => by rw [e, Fin.val_two] at ha₂; omega
  have h01 : (0 : Fin ((k + 3) + 2)) ≠ 1 := fun e => by
    have := congrArg Fin.val e; rw [Fin.val_zero, Fin.val_one] at this; omega
  have h02 : (0 : Fin ((k + 3) + 2)) ≠ 2 := fun e => by
    have := congrArg Fin.val e; rw [Fin.val_zero, Fin.val_two] at this; omega
  have h21 : (2 : Fin ((k + 3) + 2)) ≠ 1 := fun e => by
    have := congrArg Fin.val e; rw [Fin.val_two, Fin.val_one] at this; omega
  have hord := CodeFamily.secondSwap_order w
  have hord' : ∀ x, CodeFamily.secondSwap w x = w (swap (1 : Fin ((k + 3) + 2)) 2 x) := fun x => by
    rw [hord x, swap_inv]
  have hc := h.conj (F.secondSwapMat_iso w) (F.secondSwapMat_coiso w) (F.secondSwapMat_regular w)
    (fun hM => ⟨_, PairOpened.secondSwap hM⟩)
  unfold CodeFamily.secondSwapMat at hc
  rw [F.orderMat_exchange hord 0 a₁, F.orderMat_exchange hord 1 a₂, swap_apply_of_ne_of_ne h01 h02,
    swap_apply_of_ne_of_ne ha₁1 ha₁2, swap_apply_left, swap_apply_of_ne_of_ne ha₂1 ha₂2] at hc
  have hR := F.secondSwapMat_regular w
  unfold CodeFamily.secondSwapMat at hR
  have hG := reflect₂_front_ne IH (w := CodeFamily.secondSwap w) (a₁ := a₁) (b₂ := 2) (a₂ := a₂)
    (fun s => (slotCount_order hord s).le.trans (hcard s)) hA (by rw [Fin.val_two]; omega) ha₁ ha₂
    (by rw [hord' a₁, hord' 0, swap_apply_of_ne_of_ne ha₁1 ha₁2, swap_apply_of_ne_of_ne h01 h02]; exact hw₁)
    (by rw [hord' a₂, hord' 2, swap_apply_of_ne_of_ne ha₂1 ha₂2, swap_apply_right]; exact hw₂)
    (by rw [hord' 0, hord' 2, swap_apply_of_ne_of_ne h01 h02, swap_apply_right]; exact hne) h21 hc
    (conjKron_regular_zero _ hR hQ) (conjKron_regular_zero _ hR hQ₁) (conjKron_regular_zero _ hR hQ₂)
    (conjKron_regular_zero _ hR hQ₁₂)
  rw [← conjKron_cancel _ (F.orderMat_iso hord) G, hG, Matrix.mul_zero, Matrix.zero_mul]

end CellRelated₂

/-- **The reflection through two exchanges of different sorts** (Section 15): with at least as many points of
every code as slots of its sort and the last two slots of different sorts, let `G` be an expression in cell matrices
and the exchanges `S₁`, `S₂` of slots `b₁`, `b₂` before the last two with slots `a₁`, `a₂` among them, `b₁` and `b₂`
of different sorts. If the regular readings of `G`, of `G` with `S₁` erased, with `S₂` erased and with both erased
vanish, then `G = 0`. -/
theorem reflect₂ : ∀ m, Reflect₂ F m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
  unfold Reflect₂
  intro w b₁ a₁ b₂ a₂ Ya Yb _ _ _ _ hcard hA hb₁ hb₂ ha₁ ha₂ hw₁ hw₂ hne G G₁ G₂ G₁₂ h hQ hQ₁ hQ₂ hQ₁₂
  rcases m with _ | _ | _ | k
  · exact absurd hb₁ (Nat.not_lt_zero _)
  · have e : b₁ = b₂ := Fin.ext (by omega)
    exact absurd (congrArg w e) hne
  · have e₁ := h.erase₁.eq_zero_swap hcard hA hb₂ ha₂ hw₂ hQ₁ hQ₁₂
    have e₂ := h.erase₂.eq_zero_swap hcard hA hb₁ ha₁ hw₁ hQ₂ hQ₁₂
    obtain ⟨a₁', rfl⟩ := (show ∃ a : Fin (1 + 2), a₁ = a.succ from
      ⟨a₁.pred (fun e => by rw [e, Fin.val_zero] at ha₁; omega), (Fin.succ_pred _ _).symm⟩)
    obtain ⟨a₂', rfl⟩ := (show ∃ a : Fin (1 + 2), a₂ = a.succ from
      ⟨a₂.pred (fun e => by rw [e, Fin.val_zero] at ha₂; omega), (Fin.succ_pred _ _).symm⟩)
    have ha₁0 : a₁' ≠ 0 := fun e => by rw [e] at ha₁; simp at ha₁
    obtain ⟨a₂'', rfl⟩ := (show ∃ a : Fin (0 + 2), a₂' = a.succ from
      ⟨a₂'.pred (fun e => by rw [e] at ha₂; simp at ha₂), (Fin.succ_pred _ _).symm⟩)
    by_cases hb : (b₁ : ℕ) = 0
    · have hb₁' : b₁ = 0 := Fin.ext hb
      have hb₂' : b₂ = 1 := Fin.ext (by
        have : (b₂ : ℕ) ≠ 0 := fun e => hne (by rw [hb₁', show b₂ = 0 from Fin.ext e])
        simp only [Fin.val_one]; omega)
      subst hb₁' hb₂'
      exact CellRelated₂.eq_zero_base hcard hA ha₁0 hw₁ hw₂ hne h hQ e₁ e₂
    · have hb₁' : b₁ = 1 := Fin.ext (by simp only [Fin.val_one]; omega)
      have hb₂' : b₂ = 0 := Fin.ext (by
        have : (b₂ : ℕ) ≠ 1 := fun e => hne (by rw [hb₁', show b₂ = 1 from Fin.ext (by rw [Fin.val_one]; exact e)])
        rw [Fin.val_zero]; omega)
      subst hb₁' hb₂'
      obtain ⟨a₁'', rfl⟩ : ∃ a : Fin (0 + 2), a₁' = a.succ := ⟨a₁'.pred ha₁0, (Fin.succ_pred _ _).symm⟩
      exact CellRelated₂.eq_zero_base hcard hA (a₁ := a₂''.succ) (a₂ := a₁'') (Fin.succ_ne_zero _) hw₂ hw₁
        (Ne.symm hne) h.symm
        hQ e₂ e₁
  · by_cases hb₁0 : b₁ = 0
    · subst hb₁0
      exact CellRelated₂.reflect₂_front (IH (k + 2) (by omega)) hcard hA hb₂ ha₁ ha₂ hw₁ hw₂ hne h hQ hQ₁ hQ₂ hQ₁₂
    by_cases hb₂0 : b₂ = 0
    · subst hb₂0
      exact CellRelated₂.reflect₂_front (IH (k + 2) (by omega)) hcard hA hb₁ ha₂ ha₁ hw₂ hw₁ (Ne.symm hne) h.symm hQ hQ₂
        hQ₁ hQ₁₂
    exact CellRelated₂.reflect₂_peel (IH (k + 2) (by omega)) hcard hA hb₁ hb₂ ha₁ ha₂ hw₁ hw₂ hne hb₁0 hb₂0 h hQ hQ₁ hQ₂
      hQ₁₂

end SymPlGH.Evaluation.Odd.Fine
