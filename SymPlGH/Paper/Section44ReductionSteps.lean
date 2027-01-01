module

public import SymPlGH.Decision.Compile.Bal.Graded.StringProg

/-!
# The number of steps of a complete reduction of grade words (Step 5 of Theorem 44.4)

Step 5 of the proof of Theorem 44.4 (shapes): a complete reduction of a grade word of `S` letters has at most
`stp(S) = S(S² + 1) + S²` steps, since each step lowers `(S² + 1)` times the length plus the number of pairs out
of order. This is the second clause of (VB5) of Section 41.4, *Within the bounds*.

The grade words are the letter codes `(factor, sign)` and the steps are the rules of the code (`allRules`): an
exchange of two neighbours into the order of the factors, a cancellation of two opposite neighbours at an
infinite factor, and the deletion of a run of a finite order. The bound is proved for every factor list and every
word:

* `pot_applyAt_lt`: a step lowers the potential `|w| (N² + 1) + pairsOut w` (`pairsOut` the number of pairs out of order) for every `N ≥ |w|`;
* `reducePath_steps_le`: the first-rule procedure (the complete reduction a shape fixes for each grade word)
  takes at most `stp(S)` steps on a word of at most `S` letters;
* `overlapPaths_steps_le`: the two complete reductions listed for an overlap of (CK7), each beginning with its
  own first step, have at most `stp(S)` steps for the overlap word of `S` letters.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.ReductionSteps

open SymPlGH.Decision.Compile.Bal.Graded

/-- `stp(S) = S(S² + 1) + S²`: the number of steps of a complete reduction of a word of `S` letters. -/
def stp (S : ℕ) : ℕ := S * (S ^ 2 + 1) + S ^ 2

theorem stp_mono {S T : ℕ} (h : S ≤ T) : stp S ≤ stp T := by
  unfold stp
  have h2 : S ^ 2 ≤ T ^ 2 := Nat.pow_le_pow_left h 2
  exact Nat.add_le_add (Nat.mul_le_mul h (Nat.add_le_add_right h2 1)) h2

/-- The number of pairs out of order of a word of letter codes. -/
def pairsOut : List LetC → ℕ
  | [] => 0
  | a :: w => w.countP (fun b => decide (b.1 < a.1)) + pairsOut w

theorem pairsOut_le (w : List LetC) : pairsOut w ≤ w.length * w.length := by
  induction w with
  | nil => simp [pairsOut]
  | cons a w ih =>
    simp only [pairsOut, List.length_cons]
    have := List.countP_le_length (p := fun b => decide (b.1 < a.1)) (l := w)
    nlinarith

theorem pairsOut_append_swap (u v : List LetC) (a b : LetC) (h : b.1 < a.1) :
    pairsOut (u ++ a :: b :: v) = pairsOut (u ++ b :: a :: v) + 1 := by
  induction u with
  | nil =>
    simp only [List.nil_append, pairsOut, List.countP_cons, decide_eq_true h,
      show ¬ a.1 < b.1 from fun h' => lt_asymm h h', decide_false]
    simp; omega
  | cons x u ih =>
    simp only [List.cons_append, pairsOut]
    have hc : (u ++ a :: b :: v).countP (fun c => decide (c.1 < x.1)) =
        (u ++ b :: a :: v).countP (fun c => decide (c.1 < x.1)) :=
      List.Perm.countP_eq _ (List.Perm.append_left u (List.Perm.swap b a v))
    rw [hc, ih]; omega

/-- The potential of a word below a length bound `N`: `|w| (N² + 1) + pairsOut w` (`pairsOut` the number of pairs out of order). -/
def pot (N : ℕ) (w : List LetC) : ℕ := w.length * (N * N + 1) + pairsOut w

theorem pot_le_stp {N : ℕ} {w : List LetC} (h : w.length ≤ N) : pot N w ≤ stp N := by
  have hi := pairsOut_le w
  have h1 : w.length * w.length ≤ N * N := Nat.mul_le_mul h h
  have h2 : w.length * (N * N + 1) ≤ N * (N * N + 1) := Nat.mul_le_mul_right _ h
  simp only [pot, stp, sq]
  omega

theorem rLhs_length_pos {fac : List ℕ} {r : RuleC} (hr : r ∈ allRules fac) : 0 < (rLhs fac r).length := by
  simp only [allRules, List.mem_append] at hr
  rcases hr with (hr | hr) | hr
  · simp only [exchRules, List.mem_flatMap, List.mem_range, List.mem_map] at hr
    obtain ⟨i, -, j, -, s, -, s', -, rfl⟩ := hr
    simp [rLhs]
  · simp only [cancelRules, List.mem_flatMap, List.mem_range] at hr
    obtain ⟨i, -, hx⟩ := hr
    split_ifs at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [rLhs]
    · simp at hx
  · simp only [delRules, List.mem_flatMap, List.mem_range] at hr
    obtain ⟨i, -, hx⟩ := hr
    split_ifs at hx with h
    · simp only [List.mem_singleton] at hx
      subst hx
      simp only [rLhs, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ite_false,
        List.length_replicate]
      omega
    · simp at hx

/-- **A step lowers the potential** and does not lengthen the word: applying a rule of the code at an
occurrence of its left side. -/
theorem pot_applyAt_lt {fac : List ℕ} {w : List LetC} {p : ℕ} {r : RuleC} {N : ℕ} (hr : r ∈ allRules fac)
    (ho : (w.drop p).take (rLhs fac r).length = rLhs fac r) (hN : w.length ≤ N) :
    (applyAt fac w p r).length ≤ w.length ∧ pot N (applyAt fac w p r) < pot N w := by
  have hlen : (rLhs fac r).length ≤ (w.drop p).length := by
    have := congrArg List.length ho
    rw [List.length_take] at this
    omega
  have hw : w = w.take p ++ rLhs fac r ++ w.drop (p + (rLhs fac r).length) := by
    conv_lhs => rw [← List.take_append_drop p w, ← List.take_append_drop (rLhs fac r).length (w.drop p)]
    rw [ho, List.drop_drop, List.append_assoc, Nat.add_comm]
  have hpl : p ≤ w.length := by
    have := List.length_pos_iff.2 (List.ne_nil_of_length_pos (rLhs_length_pos hr))
    simp only [List.length_drop] at hlen
    omega
  -- the length-lowering case
  have hshort : (rRhs r).length = 0 → (applyAt fac w p r).length ≤ w.length ∧
      pot N (applyAt fac w p r) < pot N w := by
    intro h0
    have hpos := rLhs_length_pos hr
    have hl : (applyAt fac w p r).length + (rLhs fac r).length = w.length := by
      simp only [applyAt, List.length_append, List.length_take, List.length_drop, h0]
      simp only [List.length_drop] at hlen
      have : min p w.length = p := min_eq_left hpl
      omega
    refine ⟨by omega, ?_⟩
    have hi := pairsOut_le (applyAt fac w p r)
    set m := (applyAt fac w p r).length
    have hm : m + 1 ≤ w.length := by omega
    have h1 : m * m ≤ N * N := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (m + 1) * (N * N + 1) ≤ w.length * (N * N + 1) := Nat.mul_le_mul_right _ hm
    simp only [pot]
    nlinarith
  simp only [allRules, List.mem_append] at hr
  rcases hr with (hr | hr) | hr
  · simp only [exchRules, List.mem_flatMap, List.mem_range, List.mem_map] at hr
    obtain ⟨i, -, j, hj, s, -, s', -, rfl⟩ := hr
    simp only [rLhs, ite_true] at hw ho ⊢
    have happ : applyAt fac w p (0, (i, s), (j, s')) =
        w.take p ++ (j, s') :: (i, s) :: w.drop (p + 2) := by
      simp [applyAt, rLhs, rRhs]
    have hw' : w = w.take p ++ (i, s) :: (j, s') :: w.drop (p + 2) := by
      conv_lhs => rw [hw]
      simp
    rw [happ]
    have hsw := pairsOut_append_swap (w.take p) (w.drop (p + 2)) (i, s) (j, s') hj
    have hl : (w.take p ++ (j, s') :: (i, s) :: w.drop (p + 2)).length = w.length := by
      conv_rhs => rw [hw']
      simp
    refine ⟨hl.le, ?_⟩
    simp only [pot, hl]
    conv_rhs => rw [hw']
    rw [hsw]
    have : (w.take p ++ (i, s) :: (j, s') :: w.drop (p + 2)).length = w.length := by
      conv_rhs => rw [hw']
    rw [this]
    omega
  · apply hshort
    simp only [cancelRules, List.mem_flatMap, List.mem_range] at hr
    obtain ⟨i, -, hx⟩ := hr
    split_ifs at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [rRhs]
    · simp at hx
  · apply hshort
    simp only [delRules, List.mem_flatMap, List.mem_range] at hr
    obtain ⟨i, -, hx⟩ := hr
    split_ifs at hx
    · simp only [List.mem_singleton] at hx
      subst hx
      simp [rRhs]
    · simp at hx

/-- The first available rule is a rule of the code occurring at its position. -/
theorem firstAt_spec {fac : List ℕ} {w : List LetC} {p : ℕ} {r : RuleC} (h : firstAt fac w = some (p, r)) :
    r ∈ allRules fac ∧ (w.drop p).take (rLhs fac r).length = rLhs fac r := by
  rw [firstAt, List.head?_eq_some_iff] at h
  obtain ⟨l, hl⟩ := h
  have hm : (p, r) ∈ (List.range w.length).flatMap fun p =>
      (allRules fac).filterMap fun r => if occursAt fac w p r then some (p, r) else none := by
    rw [hl]; exact List.mem_cons_self
  simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq,
    Prod.mk.injEq] at hm
  obtain ⟨p', -, x', hx', ho, rfl, rfl⟩ := hm
  rw [occursAt, decide_eq_true_eq] at ho
  exact ⟨hx', ho⟩

/-- The first-rule procedure adds at most the potential of the word to its list of steps. -/
theorem iterate_stepR_length_le (fac : List ℕ) (N : ℕ) :
    ∀ (k : ℕ) (acc : List (ℕ × RuleC)) (w : List LetC), w.length ≤ N →
      ((stepR fac)^[k] (acc, w)).1.length ≤ acc.length + pot N w
  | 0, acc, w, _ => by simp
  | k + 1, acc, w, hN => by
    rw [Function.iterate_succ_apply]
    cases hf : firstAt fac w with
    | none =>
      have : stepR fac (acc, w) = (acc, w) := by rw [stepR, hf]
      rw [this]
      exact iterate_stepR_length_le fac N k acc w hN
    | some pr =>
      obtain ⟨hr, ho⟩ := firstAt_spec (fac := fac) (p := pr.1) (r := pr.2) hf
      have : stepR fac (acc, w) = (acc ++ [pr], applyAt fac w pr.1 pr.2) := by rw [stepR, hf]
      rw [this]
      obtain ⟨hl, hp⟩ := pot_applyAt_lt hr ho hN
      have := iterate_stepR_length_le fac N k (acc ++ [pr]) (applyAt fac w pr.1 pr.2) (hl.trans hN)
      simp only [List.length_append, List.length_singleton] at this
      omega

/-- **The complete reduction of a grade word has at most `stp(S)` steps** (Step 5 of Theorem 44.4): the
first-rule procedure on a word of at most `S` letters, for every factor list. -/
theorem reducePath_steps_le (fac : List ℕ) {S : ℕ} {w : List LetC} (h : w.length ≤ S) :
    (reducePath fac w).1.length ≤ stp S := by
  have := iterate_stepR_length_le fac S (fuel w) [] w h
  simp only [List.length_nil, Nat.zero_add] at this
  exact this.trans (pot_le_stp h)

/-- The first-rule procedure after a first step at an occurrence: one step more, still at most `stp(S)`. -/
theorem cons_reducePath_steps_le {fac : List ℕ} {w : List LetC} {p : ℕ} {r : RuleC} {S : ℕ}
    (hr : r ∈ allRules fac) (ho : (w.drop p).take (rLhs fac r).length = rLhs fac r) (h : w.length ≤ S) :
    ((p, r) :: (reducePath fac (applyAt fac w p r)).1).length ≤ stp S := by
  obtain ⟨hl, hp⟩ := pot_applyAt_lt hr ho h
  have := iterate_stepR_length_le fac S (fuel (applyAt fac w p r)) [] _ (hl.trans h)
  simp only [List.length_nil, Nat.zero_add] at this
  simp only [List.length_cons]
  have := pot_le_stp h
  simp only [reducePath]
  omega

/-- The two first choices of a listed overlap occur in its word. -/
theorem overlaps_spec {fac : List ℕ} {o : List LetC × (ℕ × RuleC) × (ℕ × RuleC)} (ho : o ∈ overlaps fac) :
    o.2.1.2 ∈ allRules fac ∧ (o.1.drop o.2.1.1).take (rLhs fac o.2.1.2).length = rLhs fac o.2.1.2 ∧
      o.2.2.2 ∈ allRules fac ∧ (o.1.drop o.2.2.1).take (rLhs fac o.2.2.2).length = rLhs fac o.2.2.2 := by
  simp only [overlaps, List.mem_flatMap, List.mem_filterMap, List.mem_range, Option.map_eq_some_iff] at ho
  obtain ⟨r₁, h₁, r₂, h₂, k, hk, w, hw, rfl⟩ := ho
  simp only [overlapAt] at hw
  split_ifs at hw with hc
  simp only [Option.some.injEq] at hw
  subst hw
  refine ⟨h₁, ?_, h₂, ?_⟩
  · simp
  · dsimp only
    set l₁ := rLhs fac r₁
    set l₂ := rLhs fac r₂
    have hA : (l₁.drop k).length = l₁.length - k := List.length_drop ..
    rw [List.drop_append_of_le_length (by omega), List.take_append, hc.1, hA]
    have : (l₂.drop (l₁.length - k)).take (l₂.length - (l₁.length - k)) = l₂.drop (l₁.length - k) :=
      List.take_of_length_le (by simp)
    rw [this, List.take_append_drop]

/-- **The two complete reductions listed for an overlap have at most `stp(S)` steps**, for its word of
`S` letters. -/
theorem overlapPaths_steps_le {fac : List ℕ} {o : List LetC × (ℕ × RuleC) × (ℕ × RuleC)} (ho : o ∈ overlaps fac) :
    (overlapPaths fac o).1.1.length ≤ stp o.1.length ∧ (overlapPaths fac o).2.1.length ≤ stp o.1.length := by
  obtain ⟨h₁, o₁, h₂, o₂⟩ := overlaps_spec ho
  exact ⟨cons_reducePath_steps_le h₁ o₁ le_rfl, cons_reducePath_steps_le h₂ o₂ le_rfl⟩

end SymPlGH.Paper.ReductionSteps
