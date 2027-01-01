module

public import SymPlGH.Evaluation.Odd.Fine.SecondPairReflect
public import SymPlGH.Evaluation.Odd.Fine.ExchangeReadings
public import SymPlGH.Evaluation.Odd.Fine.Notation

/-!
# The vanishing of the expression of a double crossing with the second slot pair inserted (Lemma 15.17)

Section 15 (the relative crossing of Lemma 15.16 between `X¹` and `Y²`, whose square
with the reverse is the identity, the second slot pair reached from the cell by the exchanges of the two codes).

For six cell matrices and an exchange `S`, the expression `A₁ · S A₂ S* · A₃ · S A₄ S* − A₅ · S A₆ S*`
(`symmDiff`) is the expression of a crossing followed by a crossing at the other pair, against the identity, both cut
by projections at the two pairs. With the exchanges `S₀`, `S₁` of a second slot pair with the cell, it vanishes when
its regular reading, its regular readings with one exchange erased, and the expression with both erased vanish
(`SecondPair.symmDiff_eq_zero`). Its regular reading with the exchange of a slot permutation is the conjugated
expression of the compressions (`cmp_symmDiff`), and that with two exchanges is the conjugation by their product
(`cmp_symmDiff₂`), so the regular readings vanish when the compressions satisfy the conjugated equation
(`symmReading_eq_zero`, `symmReading₂_eq_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames Equiv
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}

/-- **The expression of a double crossing with an exchange inserted at the maps of the second pair**:
`A₁ · (S ⊗ 1) A₂ (S* ⊗ 1) · A₃ · (S ⊗ 1) A₄ (S* ⊗ 1) − A₅ · (S ⊗ 1) A₆ (S* ⊗ 1)`. -/
abbrev symmDiff {N : ℕ} {w : Fin N → σ} (S : Matrix (F.Tup w) (F.Tup w) ℂ) {Ya Yb Yb' Ya' Yc Ye : Type}
    [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb] [Fintype Yb'] [DecidableEq Yb'] [Fintype Ya']
    [DecidableEq Ya'] [Fintype Yc] [DecidableEq Yc] [Fintype Ye] [DecidableEq Ye]
    (A₁ : Matrix (F.Tup w × Yc) (F.Tup w × Yb) ℂ) (A₂ : Matrix (F.Tup w × Yb) (F.Tup w × Yb') ℂ)
    (A₃ : Matrix (F.Tup w × Yb') (F.Tup w × Ya') ℂ) (A₄ : Matrix (F.Tup w × Ya') (F.Tup w × Ya) ℂ)
    (A₅ : Matrix (F.Tup w × Yc) (F.Tup w × Ye) ℂ) (A₆ : Matrix (F.Tup w × Ye) (F.Tup w × Ya) ℂ) :
    Matrix (F.Tup w × Yc) (F.Tup w × Ya) ℂ :=
  A₁ * ((S ⊗ₖ (1 : Matrix Yb Yb ℂ)) * A₂ * (Sᴴ ⊗ₖ (1 : Matrix Yb' Yb' ℂ))) * A₃ *
      ((S ⊗ₖ (1 : Matrix Ya' Ya' ℂ)) * A₄ * (Sᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ))) -
    A₅ * ((S ⊗ₖ (1 : Matrix Ye Ye ℂ)) * A₆ * (Sᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ)))

section Cell

variable {m : ℕ} {w : Fin (m + 2) → σ} {Ya Yb Yb' Ya' Yc Ye : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb]
  [DecidableEq Yb] [Fintype Yb'] [DecidableEq Yb'] [Fintype Ya'] [DecidableEq Ya'] [Fintype Yc] [DecidableEq Yc]
  [Fintype Ye] [DecidableEq Ye]
  {A₁ : Matrix (F.Tup w × Yc) (F.Tup w × Yb) ℂ} {A₂ : Matrix (F.Tup w × Yb) (F.Tup w × Yb') ℂ}
  {A₃ : Matrix (F.Tup w × Yb') (F.Tup w × Ya') ℂ} {A₄ : Matrix (F.Tup w × Ya') (F.Tup w × Ya) ℂ}
  {A₅ : Matrix (F.Tup w × Yc) (F.Tup w × Ye) ℂ} {A₆ : Matrix (F.Tup w × Ye) (F.Tup w × Ya) ℂ}

/-- **The expression of a double crossing with two exchanges inserted, with the exchanges erased in the four ways.** -/
theorem cellRelated₂_symmDiff (S₀ S₁ : Matrix (F.Tup w) (F.Tup w) ℂ)
    {f₁ : Matrix (F.Tup (lastTwo w) × Yc) (F.Tup (lastTwo w) × Yb) ℂ}
    {f₂ : Matrix (F.Tup (lastTwo w) × Yb) (F.Tup (lastTwo w) × Yb') ℂ}
    {f₃ : Matrix (F.Tup (lastTwo w) × Yb') (F.Tup (lastTwo w) × Ya') ℂ}
    {f₄ : Matrix (F.Tup (lastTwo w) × Ya') (F.Tup (lastTwo w) × Ya) ℂ}
    {f₅ : Matrix (F.Tup (lastTwo w) × Yc) (F.Tup (lastTwo w) × Ye) ℂ}
    {f₆ : Matrix (F.Tup (lastTwo w) × Ye) (F.Tup (lastTwo w) × Ya) ℂ}
    (o₁ : PairOpened w A₁ f₁) (o₂ : PairOpened w A₂ f₂) (o₃ : PairOpened w A₃ f₃) (o₄ : PairOpened w A₄ f₄)
    (o₅ : PairOpened w A₅ f₅) (o₆ : PairOpened w A₆ f₆) (r₁ : RegularMat w A₁) (r₂ : RegularMat w A₂)
    (r₃ : RegularMat w A₃) (r₄ : RegularMat w A₄) (r₅ : RegularMat w A₅) (r₆ : RegularMat w A₆) :
    CellRelated₂ w S₀ S₁ (symmDiff (S₀ * S₁) A₁ A₂ A₃ A₄ A₅ A₆) (symmDiff S₁ A₁ A₂ A₃ A₄ A₅ A₆)
      (symmDiff S₀ A₁ A₂ A₃ A₄ A₅ A₆) (A₁ * A₂ * A₃ * A₄ - A₅ * A₆) := by
  have rE : ∀ (Y : Type) [Fintype Y] [DecidableEq Y], CellRelated₂ w S₀ S₁
      ((S₀ ⊗ₖ (1 : Matrix Y Y ℂ)) * (S₁ ⊗ₖ (1 : Matrix Y Y ℂ))) (1 * (S₁ ⊗ₖ (1 : Matrix Y Y ℂ)))
      ((S₀ ⊗ₖ (1 : Matrix Y Y ℂ)) * 1) (1 * 1) :=
    fun Y _ _ => CellRelated₂.mul (CellRelated₂.exch₂ Y) (CellRelated₂.exch₁ Y)
  have h := CellRelated₂.sub
    (CellRelated₂.mul (CellRelated₂.mul (CellRelated₂.adjoint (rE Ya)) (CellRelated₂.mul (.cell o₄ r₄) (rE Ya')))
      (CellRelated₂.mul (.cell o₃ r₃)
        (CellRelated₂.mul (CellRelated₂.mul (CellRelated₂.adjoint (rE Yb')) (CellRelated₂.mul (.cell o₂ r₂) (rE Yb)))
          (.cell o₁ r₁))))
    (CellRelated₂.mul (CellRelated₂.mul (CellRelated₂.adjoint (rE Ya)) (CellRelated₂.mul (.cell o₆ r₆) (rE Ye)))
      (.cell o₅ r₅))
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_kronecker] at h
  simp only [symmDiff, kron_one_mul', Matrix.conjTranspose_mul]
  simpa only [Matrix.mul_assoc] using h

end Cell

namespace SecondPair

variable {F : CodeFamily Bool} {m : ℕ} {w : Fin (m + 2) → Bool} (D : SecondPair (F := F) w)
  {Ya Yb Yb' Ya' Yc Ye : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb] [Fintype Yb']
  [DecidableEq Yb'] [Fintype Ya'] [DecidableEq Ya'] [Fintype Yc] [DecidableEq Yc] [Fintype Ye] [DecidableEq Ye]
  {A₁ : Matrix (F.Tup w × Yc) (F.Tup w × Yb) ℂ} {A₂ : Matrix (F.Tup w × Yb) (F.Tup w × Yb') ℂ}
  {A₃ : Matrix (F.Tup w × Yb') (F.Tup w × Ya') ℂ} {A₄ : Matrix (F.Tup w × Ya') (F.Tup w × Ya) ℂ}
  {A₅ : Matrix (F.Tup w × Yc) (F.Tup w × Ye) ℂ} {A₆ : Matrix (F.Tup w × Ye) (F.Tup w × Ya) ℂ}

open scoped Notation.C₀_C₁

/-- **The expression of a double crossing with the second slot pair inserted vanishes** when its regular reading, its
regular readings with one exchange erased, and the expression with both exchanges erased vanish. -/
theorem symmDiff_eq_zero (hcard : ∀ s, F.slotCount w s ≤ Fintype.card (F.X s)) (hA : lastTwo w 0 ≠ lastTwo w 1)
    {f₁ : Matrix (F.Tup (lastTwo w) × Yc) (F.Tup (lastTwo w) × Yb) ℂ}
    {f₂ : Matrix (F.Tup (lastTwo w) × Yb) (F.Tup (lastTwo w) × Yb') ℂ}
    {f₃ : Matrix (F.Tup (lastTwo w) × Yb') (F.Tup (lastTwo w) × Ya') ℂ}
    {f₄ : Matrix (F.Tup (lastTwo w) × Ya') (F.Tup (lastTwo w) × Ya) ℂ}
    {f₅ : Matrix (F.Tup (lastTwo w) × Yc) (F.Tup (lastTwo w) × Ye) ℂ}
    {f₆ : Matrix (F.Tup (lastTwo w) × Ye) (F.Tup (lastTwo w) × Ya) ℂ}
    (o₁ : PairOpened w A₁ f₁) (o₂ : PairOpened w A₂ f₂) (o₃ : PairOpened w A₃ f₃) (o₄ : PairOpened w A₄ f₄)
    (o₅ : PairOpened w A₅ f₅) (o₆ : PairOpened w A₆ f₆) (r₁ : RegularMat w A₁) (r₂ : RegularMat w A₂)
    (r₃ : RegularMat w A₃) (r₄ : RegularMat w A₄) (r₅ : RegularMat w A₅) (r₆ : RegularMat w A₆)
    (hQ : (F.regularProjectionOn w ⊗ₖ (1 : Matrix Yc Yc ℂ)) *
      symmDiff (F.swapExchange w D.P₀ C₀ * F.swapExchange w D.P₁ C₁) A₁ A₂ A₃ A₄ A₅ A₆ = 0)
    (hQ₀ : (F.regularProjectionOn w ⊗ₖ (1 : Matrix Yc Yc ℂ)) *
      symmDiff (F.swapExchange w D.P₁ C₁) A₁ A₂ A₃ A₄ A₅ A₆ = 0)
    (hQ₁ : (F.regularProjectionOn w ⊗ₖ (1 : Matrix Yc Yc ℂ)) *
      symmDiff (F.swapExchange w D.P₀ C₀) A₁ A₂ A₃ A₄ A₅ A₆ = 0)
    (h₁₂ : A₁ * A₂ * A₃ * A₄ - A₅ * A₆ = 0) :
    symmDiff (F.swapExchange w D.P₀ C₀ * F.swapExchange w D.P₁ C₁) A₁ A₂ A₃ A₄ A₅ A₆ = 0 := by
  have h := cellRelated₂_symmDiff (F.swapExchange w D.P₀ C₀) (F.swapExchange w D.P₁ C₁) o₁ o₂ o₃ o₄ o₅ o₆
    r₁ r₂ r₃ r₄ r₅ r₆
  have hQ₁₂ : (F.regularProjectionOn w ⊗ₖ (1 : Matrix Yc Yc ℂ)) * (A₁ * A₂ * A₃ * A₄ - A₅ * A₆) = 0 := by
    rw [h₁₂, Matrix.mul_zero]
  have hC₀ : ((C₀ : Fin (m + 2)) : ℕ) = m := by simp
  have hC₁ : ((C₁ : Fin (m + 2)) : ℕ) = m + 1 := by simp
  by_cases e₀ : D.P₀ = C₀
  · by_cases e₁ : D.P₁ = C₁
    · rw [e₀, e₁, swapExchange_self, swapExchange_self, Matrix.one_mul]
      simp only [symmDiff, Matrix.conjTranspose_one, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one]
      exact h₁₂
    · have hlt : (D.P₁ : ℕ) < m := by
        have h1 := Fin.le_def.1 D.le₁
        have h2 : (D.P₁ : ℕ) ≠ m + 1 := fun e => e₁ (Fin.ext (by rw [hC₁]; exact e))
        have h3 : (D.P₁ : ℕ) ≠ m := fun e => D.P₁_ne_C₀ (Fin.ext (by rw [hC₀]; exact e))
        rw [hC₁] at h1; omega
      have z := h.erase₁.eq_zero_swap hcard hA hlt (by rw [hC₁]; omega) (D.hC₁.trans D.hP₁.symm) hQ₀ hQ₁₂
      rw [e₀, swapExchange_self, Matrix.one_mul]
      exact z
  · have hlt₀ : (D.P₀ : ℕ) < m := by
      have h1 := Fin.le_def.1 D.le₀
      have h2 : (D.P₀ : ℕ) ≠ m := fun e => e₀ (Fin.ext (by rw [hC₀]; exact e))
      rw [hC₀] at h1; omega
    by_cases e₁ : D.P₁ = C₁
    · have z := h.erase₂.eq_zero_swap hcard hA hlt₀ (by rw [hC₀]) (D.hC₀.trans D.hP₀.symm) hQ₁ hQ₁₂
      rw [e₁, swapExchange_self, Matrix.mul_one]
      exact z
    · have hlt₁ : (D.P₁ : ℕ) < m := by
        have h1 := Fin.le_def.1 D.le₁
        have h2 : (D.P₁ : ℕ) ≠ m + 1 := fun e => e₁ (Fin.ext (by rw [hC₁]; exact e))
        have h3 : (D.P₁ : ℕ) ≠ m := fun e => D.P₁_ne_C₀ (Fin.ext (by rw [hC₀]; exact e))
        rw [hC₁] at h1; omega
      exact reflect₂ m hcard hA hlt₀ hlt₁ (by rw [hC₀]) (by rw [hC₁]; omega) (D.hC₀.trans D.hP₀.symm)
        (D.hC₁.trans D.hP₁.symm) (by rw [D.hP₀, D.hP₁]; decide) h hQ hQ₀ hQ₁ hQ₁₂

end SecondPair

section Readings

variable {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} {R : F.SlotResolution sort k}
  {Ya Yb Yb' Ya' Yc Ye : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb] [Fintype Yb']
  [DecidableEq Yb'] [Fintype Ya'] [DecidableEq Ya'] [Fintype Yc] [DecidableEq Yc] [Fintype Ye] [DecidableEq Ye]
  {A₁ : Matrix (F.Tup sort × Yc) (F.Tup sort × Yb) ℂ} {A₂ : Matrix (F.Tup sort × Yb) (F.Tup sort × Yb') ℂ}
  {A₃ : Matrix (F.Tup sort × Yb') (F.Tup sort × Ya') ℂ} {A₄ : Matrix (F.Tup sort × Ya') (F.Tup sort × Ya) ℂ}
  {A₅ : Matrix (F.Tup sort × Yc) (F.Tup sort × Ye) ℂ} {A₆ : Matrix (F.Tup sort × Ye) (F.Tup sort × Ya) ℂ}

/-- The conjugation by a product is the conjugation by the factors one after the other. -/
theorem kronConj_comp {X : Type} [Fintype X] [DecidableEq X] (α β : Matrix X X ℂ)
    (M : Matrix (X × Yb) (X × Ya) ℂ) : kronConj α (kronConj β M) = kronConj (α * β) M := by
  have e1 : (α * β) ⊗ₖ (1 : Matrix Yb Yb ℂ) = (α ⊗ₖ (1 : Matrix Yb Yb ℂ)) * (β ⊗ₖ (1 : Matrix Yb Yb ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have e2 : (α * β) ⊗ₖ (1 : Matrix Ya Ya ℂ) = (α ⊗ₖ (1 : Matrix Ya Ya ℂ)) * (β ⊗ₖ (1 : Matrix Ya Ya ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  unfold kronConj
  rw [e1, e2, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- **The regular reading of the expression of a double crossing with one exchange**: the compression of
`A₁ · S A₂ S* · A₃ · S A₄ S* − A₅ · S A₆ S*` is the expression of the compressions conjugated by the slot action. -/
theorem cmp_symmDiff (g : SlotPerm (F.slotCount sort)) (rA₂ : FrameBank.Regular (R := R) A₂)
    (rA₃ : FrameBank.Regular (R := R) A₃) (rA₄ : FrameBank.Regular (R := R) A₄)
    (rA₆ : FrameBank.Regular (R := R) A₆) :
    FrameBank.cmp (R := R) (symmDiff (F.slotExchange sort g) A₁ A₂ A₃ A₄ A₅ A₆) =
      FrameBank.cmp (R := R) A₁ * kronConj (R.α g) (FrameBank.cmp (R := R) A₂) * FrameBank.cmp (R := R) A₃ *
          kronConj (R.α g) (FrameBank.cmp (R := R) A₄) -
        FrameBank.cmp (R := R) A₅ * kronConj (R.α g) (FrameBank.cmp (R := R) A₆) := by
  have e : ∀ {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
      (M : Matrix (F.Tup sort × Y₂) (F.Tup sort × Y₁) ℂ),
      (F.slotExchange sort g ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) * M * ((F.slotExchange sort g)ᴴ ⊗ₖ (1 : Matrix Y₁ Y₁ ℂ)) =
        slotConj g M := fun M => by rw [slotConj, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  simp only [symmDiff, e]
  rw [cmp_sub, ← FrameBank.cmp_mul (regular_slotConj g rA₄), ← FrameBank.cmp_mul rA₃,
    ← FrameBank.cmp_mul (regular_slotConj g rA₂), ← FrameBank.cmp_mul (regular_slotConj g rA₆), cmp_slotConj,
    cmp_slotConj, cmp_slotConj]

/-- **The regular reading of the expression of a double crossing with two exchanges**: the conjugation by the slot
action of the product. -/
theorem cmp_symmDiff₂ (g₁ g₂ : SlotPerm (F.slotCount sort)) (rA₂ : FrameBank.Regular (R := R) A₂)
    (rA₃ : FrameBank.Regular (R := R) A₃) (rA₄ : FrameBank.Regular (R := R) A₄)
    (rA₆ : FrameBank.Regular (R := R) A₆) :
    FrameBank.cmp (R := R) (symmDiff (F.slotExchange sort g₁ * F.slotExchange sort g₂) A₁ A₂ A₃ A₄ A₅ A₆) =
      FrameBank.cmp (R := R) A₁ * kronConj (R.α (g₁ * g₂)) (FrameBank.cmp (R := R) A₂) *
          FrameBank.cmp (R := R) A₃ * kronConj (R.α (g₁ * g₂)) (FrameBank.cmp (R := R) A₄) -
        FrameBank.cmp (R := R) A₅ * kronConj (R.α (g₁ * g₂)) (FrameBank.cmp (R := R) A₆) := by
  have e : ∀ {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
      (M : Matrix (F.Tup sort × Y₂) (F.Tup sort × Y₁) ℂ),
      ((F.slotExchange sort g₁ * F.slotExchange sort g₂) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) * M *
          ((F.slotExchange sort g₁ * F.slotExchange sort g₂)ᴴ ⊗ₖ (1 : Matrix Y₁ Y₁ ℂ)) =
        slotConj g₁ (slotConj g₂ M) := fun M => by
    rw [← exchConj_slotExchange, ← exchConj_slotExchange, ← exchConj_mul]
  have r : ∀ {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
      {M : Matrix (F.Tup sort × Y₂) (F.Tup sort × Y₁) ℂ}, FrameBank.Regular (R := R) M →
      FrameBank.Regular (R := R) (slotConj g₁ (slotConj g₂ M)) := fun hM =>
    regular_slotConj g₁ (regular_slotConj g₂ hM)
  have c : ∀ {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
      (M : Matrix (F.Tup sort × Y₂) (F.Tup sort × Y₁) ℂ),
      FrameBank.cmp (R := R) (slotConj g₁ (slotConj g₂ M)) = kronConj (R.α (g₁ * g₂)) (FrameBank.cmp (R := R) M) :=
    fun M => by rw [cmp_slotConj, cmp_slotConj, kronConj_comp, R.α_mul]
  simp only [symmDiff, e]
  rw [cmp_sub, ← FrameBank.cmp_mul (r rA₄), ← FrameBank.cmp_mul rA₃, ← FrameBank.cmp_mul (r rA₂),
    ← FrameBank.cmp_mul (r rA₆), c, c, c]

variable (rA₁ : FrameBank.Regular (R := R) A₁) (rA₂ : FrameBank.Regular (R := R) A₂)
  (rA₃ : FrameBank.Regular (R := R) A₃) (rA₄ : FrameBank.Regular (R := R) A₄)
  (rA₅ : FrameBank.Regular (R := R) A₅) (rA₆ : FrameBank.Regular (R := R) A₆)
include rA₁ rA₂ rA₃ rA₄ rA₅ rA₆

/-- A sort matrix `S` that preserves regularity of the frame bank has regular symmetric difference
    matrix. -/
theorem regularMat_symmDiff (S : Matrix (F.Tup sort) (F.Tup sort) ℂ)
    (h : ∀ {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
      {M : Matrix (F.Tup sort × Y₂) (F.Tup sort × Y₁) ℂ}, FrameBank.Regular (R := R) M →
      FrameBank.Regular (R := R) ((S ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) * M * (Sᴴ ⊗ₖ (1 : Matrix Y₁ Y₁ ℂ)))) :
    RegularMat sort (symmDiff S A₁ A₂ A₃ A₄ A₅ A₆) := by
  have ι : ∀ {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
      {M : Matrix (F.Tup sort × Y₂) (F.Tup sort × Y₁) ℂ}, FrameBank.Regular (R := R) M → RegularMat sort M :=
    fun h => (regularMat_iff_regular R).2 h
  exact (((ι (h rA₄)).mul ((ι rA₃).mul ((ι (h rA₂)).mul (ι rA₁))))).sub ((ι (h rA₆)).mul (ι rA₅))

/-- **The vanishing of the regular reading with one exchange** from the conjugated equation of the compressions. -/
theorem symmReading_eq_zero (g : SlotPerm (F.slotCount sort))
    (h : FrameBank.cmp (R := R) A₁ * kronConj (R.α g) (FrameBank.cmp (R := R) A₂) * FrameBank.cmp (R := R) A₃ *
        kronConj (R.α g) (FrameBank.cmp (R := R) A₄) =
      FrameBank.cmp (R := R) A₅ * kronConj (R.α g) (FrameBank.cmp (R := R) A₆)) :
    (F.regularProjectionOn sort ⊗ₖ (1 : Matrix Yc Yc ℂ)) * symmDiff (F.slotExchange sort g) A₁ A₂ A₃ A₄ A₅ A₆ = 0 := by
  have hG := regularMat_symmDiff rA₁ rA₂ rA₃ rA₄ rA₅ rA₆ (F.slotExchange sort g) (fun hM => by
    have := regular_slotConj g hM
    rwa [slotConj, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] at this)
  rw [regular_eq_zero_iff_cmp R hG, cmp_symmDiff g rA₂ rA₃ rA₄ rA₆, h, sub_self]

/-- **The vanishing of the regular reading with two exchanges** from the conjugated equation of the compressions at
the product. -/
theorem symmReading₂_eq_zero (g₁ g₂ : SlotPerm (F.slotCount sort))
    (h : FrameBank.cmp (R := R) A₁ * kronConj (R.α (g₁ * g₂)) (FrameBank.cmp (R := R) A₂) *
        FrameBank.cmp (R := R) A₃ * kronConj (R.α (g₁ * g₂)) (FrameBank.cmp (R := R) A₄) =
      FrameBank.cmp (R := R) A₅ * kronConj (R.α (g₁ * g₂)) (FrameBank.cmp (R := R) A₆)) :
    (F.regularProjectionOn sort ⊗ₖ (1 : Matrix Yc Yc ℂ)) *
      symmDiff (F.slotExchange sort g₁ * F.slotExchange sort g₂) A₁ A₂ A₃ A₄ A₅ A₆ = 0 := by
  have hG := regularMat_symmDiff rA₁ rA₂ rA₃ rA₄ rA₅ rA₆ (F.slotExchange sort g₁ * F.slotExchange sort g₂)
    (fun hM => by
      have := regular_slotConj g₁ (regular_slotConj g₂ hM)
      rw [← exchConj_slotExchange, ← exchConj_slotExchange, ← exchConj_mul] at this
      exact this)
  rw [regular_eq_zero_iff_cmp R hG, cmp_symmDiff₂ g₁ g₂ rA₂ rA₃ rA₄ rA₆, h, sub_self]

end Readings

end SymPlGH.Evaluation.Odd.Fine
