module

public import SymPlGH.Evaluation.Odd.Fine.PairOpenedPins
public import SymPlGH.Evaluation.Odd.Fine.RefChainRealize
public import SymPlGH.Evaluation.Odd.Fine.PairOpenedColumns

/-!
# The realized pins are orthogonal idempotents summing to the identity Section 13, Lemma 15.17

Lemma 13.19 (the frame product: the second factor passes the first by the crossings, the slots multiply
by their COPY products), Lemma 15.17 (the old slot pair at its slots of the regular reference).

When the code of the last slot crosses the code of the slot before it literally, the frame unit cut to the tuples with
a point pair `t` at the last two slots (`pinColF`) is an idempotent of the frame product, orthogonal to the cut at any
other point pair (`frameMul_pinColF`). Compressed to the regular range (`pairPinCol`) and carried along a column chain
`K` into a Frobenius reference, the right multiplications `F_t = R(K p_t)` by the pins are orthogonal idempotents
(`RefChain.pinFactor_mul`) summing to the identity (`RefChain.sum_pinFactor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Opened
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}

/-- **The frame unit cut to the tuples with a point pair at the last two slots.** -/
def pinColF {n : ℕ} (sort : Fin (n + 2) → σ) (t : F.Tup (lastTwo sort)) : Matrix (F.Tup sort) Unit ℂ :=
  Matrix.of fun τ (_ : Unit) => (if cellTup F sort τ = t then (1 : ℂ) else 0) * F.frameUnit sort τ

/-- The pin column of a pair is the compressed frame pin column. -/
theorem pairPinCol_eq {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)
    (t : F.Tup (lastTwo sort)) : pairPinCol R t = R.ιᴴ * pinColF sort t := rfl

/-- Tuples on two slots are equal when their two points are. -/
theorem tup_two_eq_iff (sort : Fin 2 → σ) (x y : F.Tup sort) : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h₀, h₁⟩
    funext i
    fin_cases i
    · exact h₀
    · exact h₁

/-- **The frame product on two slots crossing literally** is the COPY product of the tuples. -/
theorem frameMul_two (sort : Fin 2 → σ)
    (hlit : ∀ e i, passageBlock (F.cross (sort 1) (sort 0)) e i = if e = i then 1 else 0) (z x y : F.Tup sort) :
    F.frameMul sort z (x, y) = if x 0 = z 0 ∧ y 0 = z 0 ∧ x 1 = z 1 ∧ y 1 = z 1 then 1 else 0 := by
  have hc : ∀ (a c : F.Tup (fun i : Fin 1 => sort i.succ)) (u v : F.X (sort 0)),
      F.headCross sort a c u v = if a 0 = c 0 ∧ u = v then 1 else 0 := by
    intro a c u v
    have e : F.headCross sort a c = passageBlock (F.cross (sort 1) (sort 0)) (a 0) (c 0) := by
      simp [headCross, cableBlocks, List.ofFn_succ]
    rw [e, hlit]
    by_cases h₁ : a 0 = c 0 <;> by_cases h₂ : u = v <;> simp [h₁, h₂, Matrix.one_apply]
  have h1 : ∀ (w a b : F.Tup (fun i : Fin 1 => sort i.succ)),
      F.frameMul (fun i : Fin 1 => sort i.succ) w (a, b) = if a 0 = w 0 ∧ b 0 = w 0 then 1 else 0 := by
    intro w a b
    rw [F.frameMul_succ]
    have e0 : ∀ (a' c : F.Tup (fun i : Fin 0 => sort (Fin.succ (Fin.succ i)))) (u v : F.X (sort (Fin.succ 0))),
        F.headCross (fun i : Fin 1 => sort i.succ) a' c u v = if u = v then 1 else 0 := by
      intro a' c u v
      simp [headCross, cableBlocks, Matrix.one_apply]
    simp only [e0, F.frameMul_zero, mul_one]
    rw [Fintype.sum_unique]
    split_ifs <;> grind
  rw [F.frameMul_succ]
  simp only [hc, h1, Fin.tail]
  by_cases hx0 : x 0 = z 0
  · simp only [hx0, ite_true, true_and]
    rw [Finset.sum_eq_single (Fin.tail z)]
    · have ht : Fin.tail z 0 = z 1 := rfl
      simp only [ht]
      split_ifs <;> grind
    · intro a _ ha
      have : a 0 ≠ z 1 := fun h => ha (funext fun i => by fin_cases i; exact h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp [hx0]

/-- The cut frame units on two slots crossing literally, multiplied in the frame. -/
theorem frameMul_two_pinCols (sort : Fin 2 → σ)
    (hlit : ∀ e i, passageBlock (F.cross (sort 1) (sort 0)) e i = if e = i then 1 else 0) (s s' z : F.Tup sort) :
    (∑ j, if j = s' then ∑ x, if x = s then F.frameMul sort z (j, x) else 0 else 0) =
      if s = s' then (if z = s then 1 else 0) else 0 := by
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [frameMul_two sort hlit]
  have e1 := tup_two_eq_iff sort s s'
  have e2 := tup_two_eq_iff sort z s
  split_ifs <;> grind

/-- The selector of a point pair, as a column over the labels of the last two slots. -/
abbrev pinSel {n : ℕ} {sort : Fin (n + 2) → σ} (s : F.Tup (lastTwo sort)) : Unit → F.Tup (lastTwo sort) → ℂ :=
  fun _ t => if t = s then 1 else 0

/-- **The cut frame units are orthogonal idempotents of the frame product** when the last two codes cross literally:
`R(e_s) e_s' = [s = s'] e_s`. -/
theorem frameMul_pinColF : ∀ {n : ℕ} (sort : Fin (n + 2) → σ)
    (_hlit : ∀ e i, passageBlock (F.cross (lastTwo sort 1) (lastTwo sort 0)) e i = if e = i then 1 else 0)
    (s s' : F.Tup (lastTwo sort)),
    frobRight (F.frameMul sort) (pinColF sort s) * pinColF sort s' = if s = s' then pinColF sort s else 0
  | 0, sort, hlit, s, s' => by
    ext z u
    simp only [frobRight, pinColF, Matrix.mul_apply, Matrix.of_apply, CodeFamily.frameUnit, mul_one, mul_ite,
      mul_zero]
    refine (frameMul_two_pinCols sort hlit s s' z).trans ?_
    split_ifs with h₁ h₂ h₃ h₃
    · exact (ite_eq_left (show cellTup F sort z = s from h₂)).symm
    · exact absurd h₁ h₃
    · exact (ite_eq_right (show ¬ cellTup F sort z = s from h₂)).symm
    · exact absurd h₁ h₃
    · exact absurd ‹s = s'› h₁
    · rfl
  | n + 1, sort, hlit, s, s' => by
    have ih := frameMul_pinColF (n := n) (slotTail sort) hlit s s'
    ext z u
    have key := congrFun (congrFun ih (Fin.tail z)) u
    simp only [Matrix.mul_apply] at key ⊢
    rw [F.sum_tup_succ sort]
    have hfo := frameCol_firstOpened (W := Unit) (Z := Unit) sort (pinSel s)
    have hR : ∀ (x : F.Tup sort), frobRight (F.frameMul sort) (pinColF sort s) z x =
        lastPairCol (W := Unit) (Z := Unit) sort (pinSel s) (z, ()) (x, ()) := by
      intro x
      simp only [lastPairCol, pinColF, Matrix.of_apply, CodeFamily.frameUnit, mul_one]
    have hR' : ∀ (x : F.Tup (slotTail sort)),
        frobRight (F.frameMul (slotTail sort)) (pinColF (slotTail sort) s) (Fin.tail z) x =
        lastPairCol (W := Unit) (Z := Unit) (slotTail sort) (pinSel s)
          (Fin.tail z, ()) (x, ()) := by
      intro x
      simp only [lastPairCol, pinColF, Matrix.of_apply, CodeFamily.frameUnit, mul_one]
    simp only [hR] at ⊢
    simp only [hR'] at key
    have hz : z = Fin.cons (z 0) (Fin.tail z) := (Fin.cons_self_tail z).symm
    have step : ∀ (c₀ : F.X (sort 0)) (c' : F.Tup (fun i : Fin (n + 2) => sort i.succ)),
        lastPairCol (W := Unit) (Z := Unit) sort (pinSel s) (z, ())
            ((Fin.cons c₀ c' : F.Tup sort), ()) * pinColF sort s' (Fin.cons c₀ c') u =
          if z 0 = c₀ then lastPairCol (W := Unit) (Z := Unit) (slotTail sort)
            (pinSel s) (Fin.tail z, ()) (c', ()) *
              pinColF (slotTail sort) s' c' u else 0 := by
      intro c₀ c'
      rw [hz, hfo (z 0) (Fin.tail z) () c₀ c' ()]
      simp only [Fin.cons_zero, Fin.tail_cons]
      simp only [pinColF, Matrix.of_apply, cellTup_succ, CodeFamily.frameUnit, mul_one]
      split_ifs <;> first | rfl | simp
    simp only [step]
    rw [Finset.sum_eq_single (z 0) (fun b _ hb => by simp [Ne.symm hb]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [ite_true]
    rw [key]
    split_ifs <;> first | contradiction | (simp [pinColF, cellTup_succ, CodeFamily.frameUnit]; done) |
      (simp [pinColF, cellTup_succ, CodeFamily.frameUnit]; rfl)

variable {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} {R : F.SlotResolution sort k} {k' : ℕ}
  {m' : Matrix (Fin k') (Fin k' × Fin k') ℂ} {η' : Matrix (Fin k') Unit ℂ}

/-- **The pins are orthogonal idempotents of the compressed frame product** when the last two codes cross literally:
`p_s' p_s = [s = s'] p_s`. -/
theorem compMul_pairPinCol
    (hlit : ∀ e i, passageBlock (F.cross (lastTwo sort 1) (lastTwo sort 0)) e i = if e = i then 1 else 0)
    (s s' : F.Tup (lastTwo sort)) :
    frobeniusLeftAction (F.compMulOf sort R.ι) (pairPinCol R s') * pairPinCol R s =
      if s = s' then pairPinCol R s else 0 := by
  rw [leftAction_mul_eq_frobRight_mul, pairPinCol_eq, pairPinCol_eq, frobRight_compMulOf_compress R]
  calc R.ιᴴ * frobRight (F.frameMul sort) (pinColF sort s) * R.ι * (R.ιᴴ * pinColF sort s')
      = R.ιᴴ * (frobRight (F.frameMul sort) (pinColF sort s) * (R.ι * R.ιᴴ)) * pinColF sort s' := by
        simp only [Matrix.mul_assoc]
    _ = R.ιᴴ * (R.ι * R.ιᴴ * frobRight (F.frameMul sort) (pinColF sort s)) * pinColF sort s' := by
        rw [frobRight_mul_proj R]
    _ = (R.ιᴴ * R.ι) * R.ιᴴ * (frobRight (F.frameMul sort) (pinColF sort s) * pinColF sort s') := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [R.iso, Matrix.one_mul, frameMul_pinColF sort hlit s s']
        split_ifs <;> simp

/-- The pins sum to the compressed unit. -/
theorem sum_pairPinCol : ∑ t, pairPinCol R t = R.unitCol := by
  ext i u
  simp only [pairPinCol_eq, Matrix.sum_apply, Matrix.mul_apply, pinColF, Matrix.of_apply, SlotResolution.unitCol,
    Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Finset.mul_sum]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

namespace RefChain

variable (C : RefChain R m' η')

/-- **The realized pins are orthogonal idempotents** when the last two codes cross literally:
`F_s F_s' = [s = s'] F_s`, `F_t = R(K p_t)`. -/
theorem pinFactor_mul
    (hlit : ∀ e i, passageBlock (F.cross (lastTwo sort 1) (lastTwo sort 0)) e i = if e = i then 1 else 0)
    (s s' : F.Tup (lastTwo sort)) :
    frobRight m' (C.K * pairPinCol R s) * frobRight m' (C.K * pairPinCol R s') =
      if s = s' then frobRight m' (C.K * pairPinCol R s) else 0 := by
  rw [← frobRight_mul C.laws, ← C.mul, compMul_pairPinCol hlit s s']
  split_ifs
  · rfl
  · ext i j
    simp [frobRight]

/-- **The realized pins sum to the identity**: `∑_t R(K p_t) = R(η') = 1`. -/
theorem sum_pinFactor : ∑ t, frobRight m' (C.K * pairPinCol R t) = 1 := by
  have h := frobRight_sum_smul m' (fun _ => (1 : ℂ)) (fun t => C.K * pairPinCol R t)
  simp only [one_smul] at h
  rw [← h, ← Matrix.mul_sum, sum_pairPinCol, C.unit]
  exact frobRight_unit C.laws

end RefChain

end SymPlGH.Evaluation.Odd.Fine
