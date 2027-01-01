module

public import SymPlGH.Evaluation.Odd.Fine.SecondPairFrame
public import SymPlGH.Evaluation.Odd.Fine.ExchangeReflectionTwo
public import SymPlGH.Evaluation.Odd.Fine.Notation

/-!
# The vanishing of the expression of a square with the second slot pair inserted (Lemma 15.17)

Lemma 15.17 (the relative crossing of Lemma 15.16 between `X¹` and `Y²`, the second slot
pair reached from the cell by the exchanges of the two codes).

For four cell matrices `A₁`, `A₂`, `A₃`, `A₄` (opened by the slots before the cell and regular) and the exchanges
`S₀`, `S₁` of the slots of a second slot pair (`SecondPair`) with the slots of the cell, the expression
`A₁ · S A₂ S* − S A₃ S* · A₄` with `S = S₀ S₁` (`frameDiff`) vanishes when its regular reading, the regular readings
with `S₀` or `S₁` erased, and the expression with both erased vanish (`SecondPair.frameDiff_eq_zero`). When both codes
have at least two points this is the reflection through two exchanges (`reflect₂`); when one code has one point its
exchange is the identity and one exchange is reflected (`CellRelated.eq_zero_swap`); when both have one point the
expression is the erased one.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames Equiv
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}

/-- **The expression of a square with an exchange inserted at the maps of the second factor**:
`A₁ · (S ⊗ 1) A₂ (S* ⊗ 1) − (S ⊗ 1) A₃ (S* ⊗ 1) · A₄`. -/
abbrev frameDiff {N : ℕ} {w : Fin N → σ} (S : Matrix (F.Tup w) (F.Tup w) ℂ) {Ya Yb Yb' Yc : Type} [Fintype Ya]
    [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb] [Fintype Yb'] [DecidableEq Yb'] [Fintype Yc] [DecidableEq Yc]
    (A₁ : Matrix (F.Tup w × Yc) (F.Tup w × Yb) ℂ) (A₂ : Matrix (F.Tup w × Yb) (F.Tup w × Ya) ℂ)
    (A₃ : Matrix (F.Tup w × Yc) (F.Tup w × Yb') ℂ) (A₄ : Matrix (F.Tup w × Yb') (F.Tup w × Ya) ℂ) :
    Matrix (F.Tup w × Yc) (F.Tup w × Ya) ℂ :=
  A₁ * ((S ⊗ₖ (1 : Matrix Yb Yb ℂ)) * A₂ * (Sᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ))) -
    ((S ⊗ₖ (1 : Matrix Yc Yc ℂ)) * A₃ * (Sᴴ ⊗ₖ (1 : Matrix Yb' Yb' ℂ))) * A₄

/-- `(A * B) ⊗ₖ 1 = (A ⊗ₖ 1) * (B ⊗ₖ 1)`. -/
theorem kron_one_mul' {α : Type} [Fintype α] (A B : Matrix α α ℂ) (Y : Type) [Fintype Y] [DecidableEq Y] :
    (A * B) ⊗ₖ (1 : Matrix Y Y ℂ) = (A ⊗ₖ (1 : Matrix Y Y ℂ)) * (B ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

section Cell

variable {m : ℕ} {w : Fin (m + 2) → σ} {Ya Yb Yb' Yc : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb]
  [DecidableEq Yb] [Fintype Yb'] [DecidableEq Yb'] [Fintype Yc] [DecidableEq Yc]
  {A₁ : Matrix (F.Tup w × Yc) (F.Tup w × Yb) ℂ} {A₂ : Matrix (F.Tup w × Yb) (F.Tup w × Ya) ℂ}
  {A₃ : Matrix (F.Tup w × Yc) (F.Tup w × Yb') ℂ} {A₄ : Matrix (F.Tup w × Yb') (F.Tup w × Ya) ℂ}

/-- **The expression of a square with two exchanges inserted, with the exchanges erased in the four ways.** -/
theorem cellRelated₂_frameDiff (S₀ S₁ : Matrix (F.Tup w) (F.Tup w) ℂ)
    {f₁ : Matrix (F.Tup (lastTwo w) × Yc) (F.Tup (lastTwo w) × Yb) ℂ}
    {f₂ : Matrix (F.Tup (lastTwo w) × Yb) (F.Tup (lastTwo w) × Ya) ℂ}
    {f₃ : Matrix (F.Tup (lastTwo w) × Yc) (F.Tup (lastTwo w) × Yb') ℂ}
    {f₄ : Matrix (F.Tup (lastTwo w) × Yb') (F.Tup (lastTwo w) × Ya) ℂ}
    (o₁ : PairOpened w A₁ f₁) (o₂ : PairOpened w A₂ f₂) (o₃ : PairOpened w A₃ f₃) (o₄ : PairOpened w A₄ f₄)
    (r₁ : RegularMat w A₁) (r₂ : RegularMat w A₂) (r₃ : RegularMat w A₃) (r₄ : RegularMat w A₄) :
    CellRelated₂ w S₀ S₁ (frameDiff (S₀ * S₁) A₁ A₂ A₃ A₄) (frameDiff S₁ A₁ A₂ A₃ A₄) (frameDiff S₀ A₁ A₂ A₃ A₄)
      (A₁ * A₂ - A₃ * A₄) := by
  have rE : ∀ (Y : Type) [Fintype Y] [DecidableEq Y], CellRelated₂ w S₀ S₁
      ((S₀ ⊗ₖ (1 : Matrix Y Y ℂ)) * (S₁ ⊗ₖ (1 : Matrix Y Y ℂ))) (1 * (S₁ ⊗ₖ (1 : Matrix Y Y ℂ)))
      ((S₀ ⊗ₖ (1 : Matrix Y Y ℂ)) * 1) (1 * 1) :=
    fun Y _ _ => CellRelated₂.mul (CellRelated₂.exch₂ Y) (CellRelated₂.exch₁ Y)
  have h := CellRelated₂.sub
    (CellRelated₂.mul (CellRelated₂.mul (CellRelated₂.adjoint (rE Ya)) (CellRelated₂.mul (.cell o₂ r₂) (rE Yb)))
      (.cell o₁ r₁))
    (CellRelated₂.mul (.cell o₄ r₄)
      (CellRelated₂.mul (CellRelated₂.adjoint (rE Yb')) (CellRelated₂.mul (.cell o₃ r₃) (rE Yc))))
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_kronecker] at h
  simp only [frameDiff, kron_one_mul', Matrix.conjTranspose_mul]
  simpa only [Matrix.mul_assoc] using h

end Cell

namespace SecondPair

variable {F : CodeFamily Bool} {m : ℕ} {w : Fin (m + 2) → Bool} (D : SecondPair (F := F) w)
  {Ya Yb Yb' Yc : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb] [Fintype Yb'] [DecidableEq Yb']
  [Fintype Yc] [DecidableEq Yc]
  {A₁ : Matrix (F.Tup w × Yc) (F.Tup w × Yb) ℂ} {A₂ : Matrix (F.Tup w × Yb) (F.Tup w × Ya) ℂ}
  {A₃ : Matrix (F.Tup w × Yc) (F.Tup w × Yb') ℂ} {A₄ : Matrix (F.Tup w × Yb') (F.Tup w × Ya) ℂ}

open scoped Notation.C₀_C₁

/-- **The expression of a square with the second slot pair inserted vanishes** when its regular reading, its regular
readings with one exchange erased, and the expression with both exchanges erased vanish. -/
theorem frameDiff_eq_zero (hcard : ∀ s, F.slotCount w s ≤ Fintype.card (F.X s)) (hA : lastTwo w 0 ≠ lastTwo w 1)
    {f₁ : Matrix (F.Tup (lastTwo w) × Yc) (F.Tup (lastTwo w) × Yb) ℂ}
    {f₂ : Matrix (F.Tup (lastTwo w) × Yb) (F.Tup (lastTwo w) × Ya) ℂ}
    {f₃ : Matrix (F.Tup (lastTwo w) × Yc) (F.Tup (lastTwo w) × Yb') ℂ}
    {f₄ : Matrix (F.Tup (lastTwo w) × Yb') (F.Tup (lastTwo w) × Ya) ℂ}
    (o₁ : PairOpened w A₁ f₁) (o₂ : PairOpened w A₂ f₂) (o₃ : PairOpened w A₃ f₃) (o₄ : PairOpened w A₄ f₄)
    (r₁ : RegularMat w A₁) (r₂ : RegularMat w A₂) (r₃ : RegularMat w A₃) (r₄ : RegularMat w A₄)
    (hQ : (F.regularProjectionOn w ⊗ₖ (1 : Matrix Yc Yc ℂ)) *
      frameDiff (F.swapExchange w D.P₀ C₀ * F.swapExchange w D.P₁ C₁) A₁ A₂ A₃ A₄ = 0)
    (hQ₀ : (F.regularProjectionOn w ⊗ₖ (1 : Matrix Yc Yc ℂ)) * frameDiff (F.swapExchange w D.P₁ C₁) A₁ A₂ A₃ A₄ = 0)
    (hQ₁ : (F.regularProjectionOn w ⊗ₖ (1 : Matrix Yc Yc ℂ)) * frameDiff (F.swapExchange w D.P₀ C₀) A₁ A₂ A₃ A₄ = 0)
    (h₁₂ : A₁ * A₂ - A₃ * A₄ = 0) :
    frameDiff (F.swapExchange w D.P₀ C₀ * F.swapExchange w D.P₁ C₁) A₁ A₂ A₃ A₄ = 0 := by
  have h := cellRelated₂_frameDiff (F.swapExchange w D.P₀ C₀) (F.swapExchange w D.P₁ C₁) o₁ o₂ o₃ o₄ r₁ r₂ r₃ r₄
  have hQ₁₂ : (F.regularProjectionOn w ⊗ₖ (1 : Matrix Yc Yc ℂ)) * (A₁ * A₂ - A₃ * A₄) = 0 := by
    rw [h₁₂, Matrix.mul_zero]
  have hC₀ : ((C₀ : Fin (m + 2)) : ℕ) = m := by simp
  have hC₁ : ((C₁ : Fin (m + 2)) : ℕ) = m + 1 := by simp
  by_cases e₀ : D.P₀ = C₀
  · by_cases e₁ : D.P₁ = C₁
    · rw [e₀, e₁, swapExchange_self, swapExchange_self, Matrix.one_mul]
      simp only [frameDiff, Matrix.conjTranspose_one, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one]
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

end SymPlGH.Evaluation.Odd.Fine
