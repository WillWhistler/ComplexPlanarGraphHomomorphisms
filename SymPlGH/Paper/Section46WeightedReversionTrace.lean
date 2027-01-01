module

public import SymPlGH.Paper.Section46MatchgateCyclesStep34Clifford

/-!
# Trace of reversed words in a family of odd Clifford generators

The anticommutator of any two generators is scalar. By induction on word length,
interchanging adjacent generators negates the difference between the traces of
a word and its reverse. Cycling the first generator to the end and conjugating
by the parity involution give opposite signs for the same difference.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.MatchgateCycles.Weighted

open Matrix

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ

private def traceDifference (w : List M) : ℂ :=
  trace w.prod - trace w.reverse.prod

private theorem traceDifference_cycle (x : M) (w : List M) :
    traceDifference (w ++ [x]) = traceDifference (x :: w) := by
  simp only [traceDifference, List.reverse_cons, List.reverse_append, List.reverse_nil,
    List.prod_cons, List.prod_append, List.prod_nil, Matrix.one_mul, Matrix.mul_one]
  rw [trace_mul_comm w.prod, trace_mul_comm x w.reverse.prod]

private theorem trace_swap_sum {x y : M} {c : ℂ} (hc : x * y + y * x = c • (1 : M)) (u v : M) :
    trace (u * (x * (y * v))) + trace (u * (y * (x * v))) = c * trace (u * v) := by
  rw [← trace_add, ← Matrix.mul_add, ← Matrix.mul_assoc x, ← Matrix.mul_assoc y,
    ← Matrix.add_mul, hc, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, trace_smul, smul_eq_mul]

private theorem traceDifference_swap {x y : M} {c : ℂ} (hc : x * y + y * x = c • (1 : M))
    (l r : List M) (hs : traceDifference (l ++ r) = 0) :
    traceDifference (l ++ x :: y :: r) = -traceDifference (l ++ y :: x :: r) := by
  apply eq_neg_iff_add_eq_zero.mpr
  simp only [traceDifference, List.reverse_cons, List.reverse_append, List.prod_cons, List.prod_append,
    List.prod_nil, Matrix.one_mul, Matrix.mul_assoc] at hs ⊢
  rw [sub_add_sub_comm, trace_swap_sum hc, add_comm (trace (r.reverse.prod * (y * (x * l.reverse.prod)))),
    trace_swap_sum hc, ← mul_sub, hs, mul_zero]

variable {S : Set (Matrix (Fin n) (Fin n) ℂ)}

/-- Move a generator past a suffix. The shorter trace differences from the scalar
anticommutators vanish by the induction hypothesis. -/
private theorem traceDifference_slide
    (hanti : ∀ x ∈ S, ∀ y ∈ S, ∃ c : ℂ, x * y + y * x = c • (1 : M))
    {x : M} (hx : x ∈ S) (l r : List M) (hl : ∀ y ∈ l, y ∈ S) (hr : ∀ y ∈ r, y ∈ S)
    (ih : ∀ u : List M, u.length < l.length + r.length → (∀ y ∈ u, y ∈ S) → traceDifference u = 0) :
    traceDifference (l ++ x :: r) = (-1 : ℂ) ^ r.length * traceDifference (l ++ r ++ [x]) := by
  induction r generalizing l with
  | nil => simp
  | cons y r step =>
    rw [List.forall_mem_cons] at hr
    obtain ⟨hy, hr⟩ := hr
    obtain ⟨c, hc⟩ := hanti x hx y hy
    have hs := ih (l ++ r) (by simp) (List.forall_mem_append.mpr ⟨hl, hr⟩)
    have hly : ∀ z ∈ l ++ [y], z ∈ S := List.forall_mem_append.mpr ⟨hl, by simpa using hy⟩
    have hstep := step (l ++ [y]) hly hr (fun u hu => ih u (by
      simp only [List.length_append, List.length_nil, List.length_cons] at hu ⊢
      omega))
    rw [traceDifference_swap hc l r hs]
    simp only [List.append_assoc, List.singleton_append] at hstep ⊢
    rw [hstep, List.length_cons, pow_succ, mul_neg_one, neg_mul]

private theorem trace_parity (P : M) (hP : P * P = 1) (hodd : ∀ x ∈ S, P * x = -(x * P))
    (w : List M) (hw : ∀ x ∈ w, x ∈ S) :
    trace w.prod = (-1 : ℂ) ^ w.length * trace w.prod := by
  have hcomm : P * w.prod = ((-1 : ℂ) ^ w.length) • (w.prod * P) := by
    induction w with
    | nil => simp
    | cons x w ih =>
      rw [List.forall_mem_cons] at hw
      obtain ⟨hx, hw⟩ := hw
      rw [List.prod_cons, List.length_cons, ← Matrix.mul_assoc, hodd x hx, neg_mul,
        Matrix.mul_assoc, ih hw, Matrix.mul_smul, ← Matrix.mul_assoc, pow_succ, mul_neg_one, neg_smul]
  calc
    trace w.prod = trace (P * w.prod * P) := by
      rw [trace_mul_comm (P * w.prod), ← Matrix.mul_assoc, hP, Matrix.one_mul]
    _ = _ := by rw [hcomm, Matrix.smul_mul, Matrix.mul_assoc, hP, Matrix.mul_one, trace_smul, smul_eq_mul]

/-- Word reversal preserves the trace for odd generators whose pairwise anticommutators are scalar. -/
theorem trace_prod_reverse
    (hanti : ∀ x ∈ S, ∀ y ∈ S, ∃ c : ℂ, x * y + y * x = c • (1 : M))
    (P : M) (hP : P * P = 1) (hodd : ∀ x ∈ S, P * x = -(x * P))
    (w : List M) (hw : ∀ x ∈ w, x ∈ S) : trace w.prod = trace w.reverse.prod := by
  suffices hd : ∀ m : ℕ, ∀ u : List M, u.length = m → (∀ x ∈ u, x ∈ S) → traceDifference u = 0 from
    sub_eq_zero.mp (hd w.length w rfl hw)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rintro w rfl hw
    cases w with
    | nil => simp [traceDifference]
    | cons x w =>
      have hp : traceDifference (x :: w) = (-1 : ℂ) ^ (x :: w).length * traceDifference (x :: w) := by
        have hr := trace_parity P hP hodd (x :: w).reverse (by simpa only [List.mem_reverse] using hw)
        rw [List.length_reverse] at hr
        unfold traceDifference
        rw [mul_sub]
        exact congrArg₂ (· - ·) (trace_parity P hP hodd (x :: w) hw) hr
      rw [List.forall_mem_cons] at hw
      obtain ⟨hx, hw⟩ := hw
      have hs := traceDifference_slide hanti hx [] w (by simp) hw
        (fun u hu => ih u.length (by
          simp only [List.length_nil, zero_add] at hu
          exact Nat.lt_succ_of_lt hu) u rfl)
      rw [List.nil_append, List.nil_append, traceDifference_cycle] at hs
      rw [List.length_cons, pow_succ, mul_neg_one, neg_mul, ← hs] at hp
      exact neg_eq_self.mp hp.symm

end SymPlGH.Paper.MatchgateCycles.Weighted
