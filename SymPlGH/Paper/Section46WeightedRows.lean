module

public import SymPlGH.Paper.Section46MatchgateCyclesCorollaryMatrices

/-!
# Products of normalized row traces for C₈

The normalized matrix has eighth power one. Repeating a word seven times
negates its letter counts modulo eight. On counts (2, 7, 7) and zeros
elsewhere, this changes the sign of the nonzero product of the row traces.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.MatchgateCycles.Weighted

open Matrix Complex

/-- Trace on a row after dividing out the scalar corresponding to its length. -/
def c8Row (p : ℕ) : ℂ := ((((Real.sqrt 8 : ℝ) : ℂ)⁻¹ • c8Complex) ^ p).trace

/-- A letter extends its own row by one step modulo eight. -/
def rowTarget {k : ℕ} (w : List (Fin k)) : ℂ := ∏ a, c8Row (w.count a)

/-- Concatenate `p` copies of the same word. -/
def repeatWord {k : ℕ} (w : List (Fin k)) (p : ℕ) : List (Fin k) :=
  (List.replicate p w).flatten

private lemma scale_sq : ((Real.sqrt 8 : ℂ)⁻¹) ^ 2 = (8 : ℂ)⁻¹ := by
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]

theorem c8_normalized_pow_eight :
    ((Real.sqrt 8 : ℂ)⁻¹ • c8Complex) ^ 8 = 1 := by
  rw [smul_pow, c8Complex_pow_eight, pow_zero, smul_smul,
    show (8 : ℕ) = 2 * 4 from rfl, pow_mul, scale_sq]
  norm_num

theorem c8Row_mod (p : ℕ) : c8Row p = c8Row (p % 8) := by
  unfold c8Row
  conv_lhs =>
    rw [← Nat.mod_add_div p 8, pow_add, pow_mul, c8_normalized_pow_eight, one_pow, mul_one]

theorem c8Row_zero : c8Row 0 = 8 := by
  simp [c8Row]

private lemma c8Row_even (p : ℕ) :
    c8Row (2 * p) = (8 : ℂ)⁻¹ ^ p * (c8Complex ^ (2 * p)).trace := by
  rw [c8Row, smul_pow, trace_smul, smul_eq_mul, pow_mul, scale_sq]

private lemma c8Row_sq (p : ℕ) :
    c8Row p ^ 2 = (8 : ℂ)⁻¹ ^ p * (c8Complex ^ p).trace ^ 2 := by
  rw [c8Row, smul_pow, trace_smul, smul_eq_mul, mul_pow, pow_right_comm, scale_sq]

theorem c8Row_two : c8Row 2 = 4 := by
  rw [c8Row_even 1, trace_c8Complex_pow_two]
  norm_num

theorem c8Row_six : c8Row 6 = 4 := by
  rw [c8Row_even 3, trace_c8Complex_pow_six]
  norm_num

theorem c8Row_one_sq : c8Row 1 ^ 2 = 4 * I := by
  rw [c8Row_sq, trace_c8Complex_pow_one]
  linear_combination 2 * I_sq

theorem c8Row_seven_sq : c8Row 7 ^ 2 = -4 * I := by
  rw [c8Row_sq, trace_c8Complex_pow_seven]
  linear_combination 2 * I_sq

theorem rowTarget_congr {k : ℕ} {w w' : List (Fin k)}
    (he : ∀ a, w.count a % 8 = w'.count a % 8) : rowTarget w = rowTarget w' := by
  apply Finset.prod_congr rfl
  intro a _
  rw [c8Row_mod (w.count a), c8Row_mod (w'.count a), he]

theorem count_repeatWord {k : ℕ} (w : List (Fin k)) (p : ℕ) (a : Fin k) :
    (repeatWord w p).count a = p * w.count a := by
  unfold repeatWord
  induction p with
  | zero => simp
  | succ p ih =>
    rw [List.replicate_succ, List.flatten_cons, List.count_append, ih, Nat.succ_mul, add_comm]

theorem repeatWord_ne_nil {k : ℕ} (w : List (Fin k)) (p : ℕ)
    (hw : w ≠ []) (hp : 0 < p) : repeatWord w p ≠ [] := by
  cases p with
  | zero => exact (lt_irrefl _ hp).elim
  | succ p => simp [repeatWord, List.replicate_succ, hw]

theorem rowTarget_period {k : ℕ} (w : List (Fin k)) (p : ℕ) :
    rowTarget (repeatWord w (p + 8)) = rowTarget (repeatWord w p) := by
  apply rowTarget_congr
  intro a
  rw [count_repeatWord, count_repeatWord, add_mul, Nat.add_mul_mod_self_left]

/-- The two copies of the seventh trace square to `-4i`. After negating
the letter counts they square to `4i`; all other factors are unchanged. -/
theorem rowTarget_asymmetry {k : ℕ} (w : List (Fin k)) (i j r : Fin k)
    (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r)
    (hc : ∀ a, w.count a % 8 = if a = i then 2 else if a = j ∨ a = r then 7 else 0) :
    rowTarget (repeatWord w 1) ≠ rowTarget (repeatWord w 7) := by
  let s : Finset (Fin k) := {i, j, r}
  have hrow (p : ℕ) (a : Fin k) :
      c8Row ((repeatWord w p).count a) =
        c8Row (p % 8 * (if a = i then 2 else if a = j ∨ a = r then 7 else 0) % 8) := by
    rw [count_repeatWord, c8Row_mod, Nat.mul_mod, hc]
  have hprod (p : ℕ) :
      rowTarget (repeatWord w p) = (8 : ℂ) ^ (Finset.univ \ s).card *
        (c8Row (p % 8 * 2 % 8) * c8Row (p % 8 * 7 % 8) ^ 2) := by
    rw [rowTarget, ← Finset.prod_sdiff (Finset.subset_univ s)]
    congr 1
    · rw [← Finset.prod_const]
      apply Finset.prod_congr rfl
      intro a ha
      have hn : a ≠ i ∧ a ≠ j ∧ a ≠ r := by
        simpa [s] using (Finset.mem_sdiff.mp ha).2
      simp [hrow, hn.1, hn.2.1, hn.2.2, c8Row_zero]
    · simp [s, hij, hir, hjr, hij.symm, hir.symm, hjr.symm, hrow, sq]
  rw [hprod 1, hprod 7]
  change (8 : ℂ) ^ (Finset.univ \ s).card * (c8Row 2 * c8Row 7 ^ 2) ≠
    8 ^ (Finset.univ \ s).card * (c8Row 6 * c8Row 1 ^ 2)
  rw [c8Row_two, c8Row_six, c8Row_seven_sq, c8Row_one_sq]
  intro he
  have hi := congrArg Complex.im (mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (8 : ℂ) ≠ 0)) he)
  norm_num at hi

end SymPlGH.Paper.MatchgateCycles.Weighted
