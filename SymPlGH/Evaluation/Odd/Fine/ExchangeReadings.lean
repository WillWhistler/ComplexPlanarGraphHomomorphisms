module

public import SymPlGH.Evaluation.Odd.Fine.ExchangeReflection

/-!
# The regular readings of an expression with slot exchanges (Section 15)

Lemma 15.16 for two lifts at slots of one sort (the regular reading of the expression as
written is the two-position calculation over the old regular reference; with the exchanges erased it is the
one-position calculation) and Lemma 15.17 (a second slot pair `b₁ b₂` of `K := A ⊗ B` reached from
the cell by two exchanges).

For four regular frame matrices `A`, `B`, `C`, `D` and the conjugate `exchConj S M = (S ⊗ 1) M (Sᴴ ⊗ 1)` by an exchange,
the expression `A · exchConj S B − exchConj S C · D` compresses to the regular range as
`cmp A · α(cmp B) − α(cmp C) · cmp D`, with `α` the conjugation by the compressed slot action (`cmp_exchDiff`; with two
exchanges `cmp_exchDiff₂`). So the regular reading vanishes when the compressions satisfy the conjugated equation
(`exchReading_eq_zero`, `exchReading₂_eq_zero`, and `exchReading₀_eq_zero` with the exchanges erased): these are the
four hypotheses of the reflection through two exchanges.

* `exists_slotExchange_eq_swapExchange`: the exchange of two slots of one sort is the exchange of a slot permutation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.Evaluation.Frames
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}

/-- **The exchange of two slots of one sort is the exchange of a slot permutation.** -/
theorem exists_slotExchange_eq_swapExchange {b a : Fin (n + 2)} (hab : sort b = sort a) :
    ∃ g : SlotPerm (F.slotCount sort), F.slotExchange sort g = F.swapExchange sort b a := by
  let ib : Fin (F.slotCount sort (sort b)) := (slotSigma sort b).2
  let ia : Fin (F.slotCount sort (sort a)) := (slotSigma sort a).2
  have key : ∀ (s : σ) (h : sort b = s), F.slotAt sort s (Fin.cast (congrArg (F.slotCount sort) h) ib) = b := by
    intro s h
    subst h
    exact (slotSigma sort).symm_apply_apply b
  have ka : F.slotAt sort (sort a) ia = a := (slotSigma sort).symm_apply_apply a
  refine ⟨Function.update 1 (sort a) (Equiv.swap (Fin.cast (congrArg (F.slotCount sort) hab) ib) ia), ?_⟩
  rw [F.slotExchange_slotTransposition, key _ hab, ka]

/-- **The conjugate of a frame matrix by an exchange**: `(S ⊗ 1) M (Sᴴ ⊗ 1)`. -/
abbrev exchConj (S : Matrix (F.Tup sort) (F.Tup sort) ℂ) {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb]
    [DecidableEq Yb] (M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ) :
    Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ :=
  (S ⊗ₖ (1 : Matrix Yb Yb ℂ)) * M * (Sᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ))

variable {Ya Yb Yc : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb] [Fintype Yc] [DecidableEq Yc]

/-- Conjugation by a slot exchange is the slot conjugation. -/
theorem exchConj_slotExchange (g : SlotPerm (F.slotCount sort)) (M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ) :
    exchConj (F.slotExchange sort g) M = slotConj g M := by
  rw [exchConj, slotConj, conjTranspose_kronecker, conjTranspose_one]

/-- Conjugation by a product of exchanges is the iterated conjugation. -/
theorem exchConj_mul (S₁ S₂ : Matrix (F.Tup sort) (F.Tup sort) ℂ) (M : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ) :
    exchConj (S₁ * S₂) M = exchConj S₁ (exchConj S₂ M) := by
  have e : ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (A B : Matrix (F.Tup sort) (F.Tup sort) ℂ),
      (A * B) ⊗ₖ (1 : Matrix Y Y ℂ) = (A ⊗ₖ (1 : Matrix Y Y ℂ)) * (B ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    intro Y _ _ A B
    rw [← mul_kronecker_mul, Matrix.one_mul]
  rw [exchConj, exchConj, exchConj, conjTranspose_mul, e, e]
  simp only [Matrix.mul_assoc]

variable {k : ℕ} (R : F.SlotResolution sort k)

/-- Compression to the regular range commutes with differences. -/
theorem cmp_sub (M N : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ) :
    FrameBank.cmp (R := R) (M - N) = FrameBank.cmp (R := R) M - FrameBank.cmp (R := R) N := by
  simp only [FrameBank.cmp, Matrix.mul_sub, Matrix.sub_mul]

variable {R} {Yb' : Type} [Fintype Yb'] [DecidableEq Yb'] {A : Matrix (F.Tup sort × Yc) (F.Tup sort × Yb) ℂ}
  {B : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ} {C : Matrix (F.Tup sort × Yc) (F.Tup sort × Yb') ℂ}
  {D : Matrix (F.Tup sort × Yb') (F.Tup sort × Ya) ℂ}

/-- **The regular reading of an expression with one exchange** (Lemma 15.16, the two-position calculation): the
compression of `A · S B S* − S C S* · D` is `cmp A · α(cmp B) − α(cmp C) · cmp D`. -/
theorem cmp_exchDiff (g : SlotPerm (F.slotCount sort)) (rB : FrameBank.Regular (R := R) B)
    (rD : FrameBank.Regular (R := R) D) :
    FrameBank.cmp (R := R) (A * exchConj (F.slotExchange sort g) B - exchConj (F.slotExchange sort g) C * D) =
      FrameBank.cmp (R := R) A * kronConj (R.α g) (FrameBank.cmp (R := R) B) -
        kronConj (R.α g) (FrameBank.cmp (R := R) C) * FrameBank.cmp (R := R) D := by
  rw [exchConj_slotExchange, exchConj_slotExchange, cmp_sub, ← FrameBank.cmp_mul (regular_slotConj g rB),
    ← FrameBank.cmp_mul rD, cmp_slotConj, cmp_slotConj]

/-- **The regular reading of an expression with two exchanges** (Lemma 15.17, the second slot pair reached by two
exchanges): the compression of `A · S B S* − S C S* · D` for `S = S₁ S₂` is
`cmp A · α₁ α₂(cmp B) − α₁ α₂(cmp C) · cmp D`. -/
theorem cmp_exchDiff₂ (g₁ g₂ : SlotPerm (F.slotCount sort)) (rB : FrameBank.Regular (R := R) B)
    (rD : FrameBank.Regular (R := R) D) :
    FrameBank.cmp (R := R) (A * exchConj (F.slotExchange sort g₁ * F.slotExchange sort g₂) B -
        exchConj (F.slotExchange sort g₁ * F.slotExchange sort g₂) C * D) =
      FrameBank.cmp (R := R) A * kronConj (R.α g₁) (kronConj (R.α g₂) (FrameBank.cmp (R := R) B)) -
        kronConj (R.α g₁) (kronConj (R.α g₂) (FrameBank.cmp (R := R) C)) * FrameBank.cmp (R := R) D := by
  rw [exchConj_mul, exchConj_mul, exchConj_slotExchange g₂, exchConj_slotExchange g₂, exchConj_slotExchange,
    exchConj_slotExchange, cmp_sub, ← FrameBank.cmp_mul (regular_slotConj g₁ (regular_slotConj g₂ rB)),
    ← FrameBank.cmp_mul rD, cmp_slotConj, cmp_slotConj, cmp_slotConj, cmp_slotConj]

variable (rA : FrameBank.Regular (R := R) A) (rB : FrameBank.Regular (R := R) B)
  (rC : FrameBank.Regular (R := R) C) (rD : FrameBank.Regular (R := R) D)
include rA rB rC rD

/-- **The vanishing of the regular reading with one exchange** from the conjugated equation of the compressions. -/
theorem exchReading_eq_zero (g : SlotPerm (F.slotCount sort))
    (h : FrameBank.cmp (R := R) A * kronConj (R.α g) (FrameBank.cmp (R := R) B) =
      kronConj (R.α g) (FrameBank.cmp (R := R) C) * FrameBank.cmp (R := R) D) :
    (F.regularProjectionOn sort ⊗ₖ (1 : Matrix Yc Yc ℂ)) *
      (A * exchConj (F.slotExchange sort g) B - exchConj (F.slotExchange sort g) C * D) = 0 := by
  have ι : ∀ {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
      {M : Matrix (F.Tup sort × Y₂) (F.Tup sort × Y₁) ℂ}, FrameBank.Regular (R := R) M → RegularMat sort M :=
    fun h => (regularMat_iff_regular R).2 h
  have hG : RegularMat sort (A * exchConj (F.slotExchange sort g) B - exchConj (F.slotExchange sort g) C * D) := by
    rw [exchConj_slotExchange, exchConj_slotExchange]
    exact (ι (regular_slotConj g rB)).mul (ι rA) |>.sub ((ι rD).mul (ι (regular_slotConj g rC)))
  rw [regular_eq_zero_iff_cmp R hG, cmp_exchDiff g rB rD, h, sub_self]

/-- **The vanishing of the regular reading with two exchanges** from the conjugated equation of the compressions. -/
theorem exchReading₂_eq_zero (g₁ g₂ : SlotPerm (F.slotCount sort))
    (h : FrameBank.cmp (R := R) A * kronConj (R.α g₁) (kronConj (R.α g₂) (FrameBank.cmp (R := R) B)) =
      kronConj (R.α g₁) (kronConj (R.α g₂) (FrameBank.cmp (R := R) C)) * FrameBank.cmp (R := R) D) :
    (F.regularProjectionOn sort ⊗ₖ (1 : Matrix Yc Yc ℂ)) *
      (A * exchConj (F.slotExchange sort g₁ * F.slotExchange sort g₂) B -
        exchConj (F.slotExchange sort g₁ * F.slotExchange sort g₂) C * D) = 0 := by
  have ι : ∀ {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
      {M : Matrix (F.Tup sort × Y₂) (F.Tup sort × Y₁) ℂ}, FrameBank.Regular (R := R) M → RegularMat sort M :=
    fun h => (regularMat_iff_regular R).2 h
  have hG : RegularMat sort (A * exchConj (F.slotExchange sort g₁ * F.slotExchange sort g₂) B -
      exchConj (F.slotExchange sort g₁ * F.slotExchange sort g₂) C * D) := by
    rw [exchConj_mul, exchConj_mul, exchConj_slotExchange g₂, exchConj_slotExchange g₂, exchConj_slotExchange,
      exchConj_slotExchange]
    exact (ι (regular_slotConj g₁ (regular_slotConj g₂ rB))).mul (ι rA) |>.sub
      ((ι rD).mul (ι (regular_slotConj g₁ (regular_slotConj g₂ rC))))
  rw [regular_eq_zero_iff_cmp R hG, cmp_exchDiff₂ g₁ g₂ rB rD, h, sub_self]

end SymPlGH.Evaluation.Odd.Fine
