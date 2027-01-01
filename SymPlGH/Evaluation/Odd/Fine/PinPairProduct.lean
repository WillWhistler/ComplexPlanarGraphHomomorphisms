module

public import SymPlGH.Evaluation.Odd.Fine.PinFactorOrth

/-!
# A pin of the last two slots is the product of the pins of its two points Section 13, Lemma 15.17

Lemma 13.19 (the frame product of a COPY family: the slots multiply by their COPY products, the second
factor passing the first by the crossings), Lemma 15.17 (the old slot pair at its slots of the
regular reference).

The frame unit cut to the tuples with a point pair `t` at the last two slots (`pinColF`) is the frame product of the
cut to the tuples with the point `t 0` at the first of the two slots (`pinColL`) and the cut to those with `t 1` at the
second (`pinColR`), when the two codes cross literally (`Fine.frameMul_pinColL_pinColR`). Compressed to the regular
range, the pin is the compressed product of the two point pins (`Fine.pairPinCol_eq_mul`), and along a column chain
`K` into a Frobenius reference the realized pin is the product of the realized point pins
(`Fine.RefChain.K_pairPinCol`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}

/-- **The frame unit cut to the tuples with a point at the first of the last two slots.** -/
def pinColL {n : ℕ} (sort : Fin (n + 2) → σ) (t : F.Tup (lastTwo sort)) : Matrix (F.Tup sort) Unit ℂ :=
  ∑ t', (if t' 0 = t 0 then (1 : ℂ) else 0) • pinColF sort t'

/-- **The frame unit cut to the tuples with a point at the last slot.** -/
def pinColR {n : ℕ} (sort : Fin (n + 2) → σ) (t : F.Tup (lastTwo sort)) : Matrix (F.Tup sort) Unit ℂ :=
  ∑ t', (if t' 1 = t 1 then (1 : ℂ) else 0) • pinColF sort t'

/-- Entries of the left pin column: the indicator that the first of the last two slots has the
    point `t 0`. -/
theorem pinColL_apply {n : ℕ} (sort : Fin (n + 2) → σ) (t : F.Tup (lastTwo sort)) (x : F.Tup sort) (u : Unit) :
    pinColL sort t x u = if cellTup F sort x 0 = t 0 then 1 else 0 := by
  simp only [pinColL, pinColF, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, CodeFamily.frameUnit,
    mul_one, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single (cellTup F sort x) (fun t' _ h => by simp [Ne.symm h])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp

/-- Entries of the right pin column: the indicator that the second of the last two slots has the
    point `t 1`. -/
theorem pinColR_apply {n : ℕ} (sort : Fin (n + 2) → σ) (t : F.Tup (lastTwo sort)) (x : F.Tup sort) (u : Unit) :
    pinColR sort t x u = if cellTup F sort x 1 = t 1 then 1 else 0 := by
  simp only [pinColR, pinColF, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, CodeFamily.frameUnit,
    mul_one, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single (cellTup F sort x) (fun t' _ h => by simp [Ne.symm h])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp

/-- **A pin of the last two slots is the frame product of the pins of its two points** when the two codes cross
literally: `R(e_(t 0)) e_(t 1) = e_t`. -/
theorem frameMul_pinColL_pinColR {n : ℕ} (sort : Fin (n + 2) → σ)
    (hlit : ∀ e i, passageBlock (F.cross (lastTwo sort 1) (lastTwo sort 0)) e i = if e = i then 1 else 0)
    (t : F.Tup (lastTwo sort)) :
    frobRight (F.frameMul sort) (pinColL sort t) * pinColR sort t = pinColF sort t := by
  rw [pinColL, pinColR, frobRight_sum_smul, Matrix.sum_mul]
  simp only [Matrix.smul_mul, Matrix.mul_sum, Matrix.mul_smul, frameMul_pinColF sort hlit, smul_ite, smul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single t]
  · simp
  · intro a _ ha
    have hne : ¬ (a 0 = t 0 ∧ a 1 = t 1) := fun h => ha ((tup_two_eq_iff (lastTwo sort) a t).2 h)
    by_cases h0 : a 0 = t 0
    · have h1 : ¬ a 1 = t 1 := fun h1 => hne ⟨h0, h1⟩
      simp [h1]
    · simp [h0]
  · intro h; exact absurd (Finset.mem_univ _) h

variable {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k) {k' : ℕ}
  {m' : Matrix (Fin k') (Fin k' × Fin k') ℂ} {η' : Matrix (Fin k') Unit ℂ}

/-- **The compressed pin is the compressed product of the pins of its two points**:
`p_t = L_(p_(t 1)) p_(t 0)` in the compressed frame product. -/
theorem pairPinCol_eq_mul
    (hlit : ∀ e i, passageBlock (F.cross (lastTwo sort 1) (lastTwo sort 0)) e i = if e = i then 1 else 0)
    (t : F.Tup (lastTwo sort)) :
    pairPinCol R t =
      frobeniusLeftAction (F.compMulOf sort R.ι) (R.ιᴴ * pinColR sort t) * (R.ιᴴ * pinColL sort t) := by
  rw [leftAction_mul_eq_frobRight_mul, frobRight_compMulOf_compress R, pairPinCol_eq]
  symm
  calc R.ιᴴ * frobRight (F.frameMul sort) (pinColL sort t) * R.ι * (R.ιᴴ * pinColR sort t)
      = R.ιᴴ * (frobRight (F.frameMul sort) (pinColL sort t) * (R.ι * R.ιᴴ)) * pinColR sort t := by
        simp only [Matrix.mul_assoc]
    _ = R.ιᴴ * (R.ι * R.ιᴴ * frobRight (F.frameMul sort) (pinColL sort t)) * pinColR sort t := by
        rw [frobRight_mul_proj R]
    _ = (R.ιᴴ * R.ι) * R.ιᴴ * (frobRight (F.frameMul sort) (pinColL sort t) * pinColR sort t) := by
        simp only [Matrix.mul_assoc]
    _ = R.ιᴴ * pinColF sort t := by
        rw [R.iso, Matrix.one_mul, frameMul_pinColL_pinColR sort hlit]

/-- **Along a column chain the realized pin is the product of the realized pins of its two points**:
`K p_t = L_(K p_(t 1)) (K p_(t 0))`. -/
theorem RefChain.K_pairPinCol (C : RefChain R m' η')
    (hlit : ∀ e i, passageBlock (F.cross (lastTwo sort 1) (lastTwo sort 0)) e i = if e = i then 1 else 0)
    (t : F.Tup (lastTwo sort)) :
    C.K * pairPinCol R t =
      frobeniusLeftAction m' (C.K * (R.ιᴴ * pinColR sort t)) * (C.K * (R.ιᴴ * pinColL sort t)) := by
  rw [pairPinCol_eq_mul R hlit, C.mul]

end SymPlGH.Evaluation.Odd.Fine
