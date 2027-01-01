module

public import Mathlib

/-!
# Sums of fourth roots of unity as Gaussian integers

In a field `K` of characteristic zero, a fourth root of unity is `1`, `-1`,
`ι` or `-ι`, where `ι` is a fixed square root of `-1` in `K` (if there is one).
So a sum `T = Σ_c ζ_c` of fourth roots of unity is `X + ι Y` with integers
`X = Σ_c re(ζ_c)` and `Y = Σ_c im(ζ_c)`, and `T · Σ_c ζ_c³ = X² + Y²`, the
squared absolute value of `T`. This integer is at most `d²` for `d` terms, with
equality only when all the terms are equal.
-/

@[expose] public section

namespace SymPlGH.Paper.AllGraphs

open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K]

open Classical in
/-- A fixed square root of `-1` in `K`, or `0` if there is none. -/
noncomputable def iotaOf (K : Type*) [Field K] : K :=
  if h : ∃ z : K, z ^ 2 = -1 then h.choose else 0

omit [CharZero K] in
theorem iotaOf_spec : (iotaOf K = 0 ∧ ¬ ∃ z : K, z ^ 2 = -1) ∨ iotaOf K ^ 2 = -1 := by
  unfold iotaOf
  split_ifs with h
  · exact Or.inr h.choose_spec
  · exact Or.inl ⟨rfl, h⟩

open Classical in
/-- The real part of a fourth root of unity, as an integer. -/
noncomputable def re4 (u : K) : ℤ := if u = 1 then 1 else if u = -1 then -1 else 0

open Classical in
/-- The imaginary part of a fourth root of unity, as an integer. -/
noncomputable def im4 (u : K) : ℤ :=
  if u = iotaOf K then 1 else if u = -iotaOf K then -1 else 0

theorem one_ne_neg_one_K : (1 : K) ≠ -1 := by
  intro h
  have : (2 : K) = 0 := by linear_combination h
  exact two_ne_zero this

theorem iotaOf_ne (s : K) (hs : s = 1 ∨ s = -1) : s ≠ iotaOf K ∧ s ≠ -iotaOf K := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> ring
  rcases iotaOf_spec (K := K) with ⟨h0, _⟩ | h
  · rw [h0, neg_zero]
    have : s ≠ 0 := by rintro rfl; norm_num at hs2
    exact ⟨this, this⟩
  · constructor
    · intro e
      have h' : iotaOf K ^ 2 = 1 := by rw [← e]; exact hs2
      exact one_ne_neg_one_K (h'.symm.trans h)
    · intro e
      have h' : iotaOf K ^ 2 = 1 := by rw [← hs2, e]; ring
      exact one_ne_neg_one_K (h'.symm.trans h)

theorem iotaOf_ne_neg (h : iotaOf K ^ 2 = -1) : iotaOf K ≠ -iotaOf K := by
  intro e
  have h0 : iotaOf K = 0 := by
    have : (2 : K) * iotaOf K = 0 := by linear_combination e
    simpa using this
  rw [h0] at h
  norm_num at h

omit [CharZero K] in
theorem fourth_root_cases {u : K} (hu : u ^ 4 = 1) :
    u = 1 ∨ u = -1 ∨ (iotaOf K ^ 2 = -1 ∧ (u = iotaOf K ∨ u = -iotaOf K)) := by
  have h : (u - 1) * (u + 1) * (u ^ 2 + 1) = 0 := by linear_combination hu
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · left; linear_combination h
    · right; left; linear_combination h
  · right; right
    rcases iotaOf_spec (K := K) with ⟨_, hno⟩ | hi
    · exact absurd ⟨u, by linear_combination h⟩ hno
    · refine ⟨hi, ?_⟩
      have : (u - iotaOf K) * (u + iotaOf K) = 0 := by linear_combination h - hi
      rcases mul_eq_zero.mp this with h' | h'
      · left; linear_combination h'
      · right; linear_combination h'

omit [CharZero K] in
theorem re4_one : re4 (1 : K) = 1 := by simp [re4]
theorem im4_one : im4 (1 : K) = 0 := by
  have := iotaOf_ne (K := K) 1 (Or.inl rfl)
  simp [im4, this.1, this.2]
theorem re4_neg_one : re4 (-1 : K) = -1 := by
  simp [re4, (one_ne_neg_one_K (K := K)).symm]
theorem im4_neg_one : im4 (-1 : K) = 0 := by
  have := iotaOf_ne (K := K) (-1) (Or.inr rfl)
  simp only [im4, this.1, this.2, ite_false]
theorem re4_iota (_h : iotaOf K ^ 2 = -1) : re4 (iotaOf K) = 0 := by
  have h1 := iotaOf_ne (K := K) 1 (Or.inl rfl)
  have h2 := iotaOf_ne (K := K) (-1) (Or.inr rfl)
  simp only [re4, Ne.symm h1.1, Ne.symm h2.1, ite_false]
omit [CharZero K] in
theorem im4_iota : im4 (iotaOf K) = 1 := by simp [im4]
theorem re4_neg_iota (_h : iotaOf K ^ 2 = -1) : re4 (-iotaOf K) = 0 := by
  have h1 := iotaOf_ne (K := K) 1 (Or.inl rfl)
  have h2 := iotaOf_ne (K := K) (-1) (Or.inr rfl)
  simp only [re4, Ne.symm h1.2, Ne.symm h2.2, ite_false]
theorem im4_neg_iota (h : iotaOf K ^ 2 = -1) : im4 (-iotaOf K) = -1 := by
  simp only [im4, Ne.symm (iotaOf_ne_neg h), ite_false, ite_true]

/-- A fourth root of unity is its real part plus `ι` times its imaginary part,
its cube is the conjugate, and exactly one of the parts is `± 1`. -/
theorem fourth_root_parts {u : K} (hu : u ^ 4 = 1) :
    u = re4 u + iotaOf K * im4 u ∧ u ^ 3 = re4 u - iotaOf K * im4 u ∧
      |re4 u| + |im4 u| = 1 ∧ re4 (u ^ 3) = re4 u ∧ im4 (u ^ 3) = -im4 u := by
  rcases fourth_root_cases hu with rfl | rfl | ⟨hi, rfl | rfl⟩
  · simp [re4_one, im4_one]
  · have : ((-1 : K)) ^ 3 = -1 := by ring
    simp [this, re4_neg_one, im4_neg_one]
  · have h3 : iotaOf K ^ 3 = -iotaOf K := by linear_combination iotaOf K * hi
    simp only [h3, re4_iota hi, im4_iota, re4_neg_iota hi, im4_neg_iota hi]
    norm_num
  · have h3 : (-iotaOf K) ^ 3 = iotaOf K := by linear_combination (-iotaOf K) * hi
    simp only [h3, re4_iota hi, im4_iota, re4_neg_iota hi, im4_neg_iota hi]
    norm_num

omit [CharZero K] in
theorem eq_of_re4_eq_one {u : K} (h : re4 u = 1) : u = 1 := by
  unfold re4 at h; split_ifs at h
  all_goals simp_all
omit [CharZero K] in
theorem eq_of_re4_eq_neg_one {u : K} (h : re4 u = -1) : u = -1 := by
  unfold re4 at h; split_ifs at h
  all_goals simp_all
omit [CharZero K] in
theorem eq_of_im4_eq_one {u : K} (h : im4 u = 1) : u = iotaOf K := by
  unfold im4 at h; split_ifs at h
  all_goals simp_all
omit [CharZero K] in
theorem eq_of_im4_eq_neg_one {u : K} (h : im4 u = -1) : u = -iotaOf K := by
  unfold im4 at h; split_ifs at h
  all_goals simp_all

section Sums

variable {ι : Type*} [Fintype ι]

/-- The squared absolute value `X² + Y²` of a sum of fourth roots of unity. -/
noncomputable def gaussNorm (ζ : ι → K) : ℤ :=
  (∑ c, re4 (ζ c)) ^ 2 + (∑ c, im4 (ζ c)) ^ 2

omit [CharZero K] in
theorem gaussNorm_nonneg (ζ : ι → K) : 0 ≤ gaussNorm ζ := by
  unfold gaussNorm; positivity

/-- `(Σ ζ)(Σ ζ³) = X² + Y²`. -/
theorem gaussNorm_cast (ζ : ι → K) (hζ : ∀ c, ζ c ^ 4 = 1) :
    (gaussNorm ζ : K) = (∑ c, ζ c) * ∑ c, ζ c ^ 3 := by
  have h1 : ∑ c, ζ c = (∑ c, re4 (ζ c) : ℤ) + iotaOf K * (∑ c, im4 (ζ c) : ℤ) := by
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => (fourth_root_parts (hζ c)).1
  have h3 : ∑ c, ζ c ^ 3 = (∑ c, re4 (ζ c) : ℤ) - iotaOf K * (∑ c, im4 (ζ c) : ℤ) := by
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => (fourth_root_parts (hζ c)).2.1
  have hY : iotaOf K ^ 2 * ((∑ c, im4 (ζ c) : ℤ) : K) ^ 2 =
      -((∑ c, im4 (ζ c) : ℤ) : K) ^ 2 := by
    rcases iotaOf_spec (K := K) with ⟨h0, hno⟩ | hi
    · have : ∀ c, im4 (ζ c) = 0 := by
        intro c
        rcases fourth_root_cases (hζ c) with h | h | ⟨hi, _⟩
        · rw [h, im4_one]
        · rw [h, im4_neg_one]
        · exact absurd ⟨_, hi⟩ hno
      simp [this]
    · rw [hi]; ring
  unfold gaussNorm
  rw [h1, h3]
  set X := ∑ c, re4 (ζ c)
  set Y := ∑ c, im4 (ζ c)
  push_cast
  linear_combination hY

theorem abs_parts_sum (ζ : ι → K) (hζ : ∀ c, ζ c ^ 4 = 1) :
    |∑ c, re4 (ζ c)| + |∑ c, im4 (ζ c)| ≤ Fintype.card ι := by
  calc |∑ c, re4 (ζ c)| + |∑ c, im4 (ζ c)|
      ≤ ∑ c, |re4 (ζ c)| + ∑ c, |im4 (ζ c)| :=
        add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ _c : ι, (1 : ℤ) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ => (fourth_root_parts (hζ c)).2.2.1
    _ = Fintype.card ι := by simp

theorem gaussNorm_le (ζ : ι → K) (hζ : ∀ c, ζ c ^ 4 = 1) :
    gaussNorm ζ ≤ (Fintype.card ι : ℤ) ^ 2 := by
  have h := abs_parts_sum ζ hζ
  have hA := abs_nonneg (∑ c, re4 (ζ c))
  have hB := abs_nonneg (∑ c, im4 (ζ c))
  unfold gaussNorm
  rw [← sq_abs (∑ c, re4 (ζ c)), ← sq_abs (∑ c, im4 (ζ c))]
  nlinarith

/-- Equality `X² + Y² = d²` holds only if all the terms are equal. -/
theorem eq_const_of_gaussNorm_eq (ζ : ι → K) (hζ : ∀ c, ζ c ^ 4 = 1)
    (h : gaussNorm ζ = (Fintype.card ι : ℤ) ^ 2) : ∃ l : K, ∀ c, ζ c = l := by
  have hsum := abs_parts_sum ζ hζ
  set X := ∑ c, re4 (ζ c) with hX
  set Y := ∑ c, im4 (ζ c) with hY
  set n : ℤ := (Fintype.card ι : ℤ)
  have hA := abs_nonneg X
  have hB := abs_nonneg Y
  have hsq : |X| ^ 2 + |Y| ^ 2 = n ^ 2 := by
    rw [sq_abs, sq_abs]; exact h
  have hprod : |X| * |Y| = 0 := by nlinarith
  have hre_le : ∀ c, re4 (ζ c) ≤ 1 ∧ -1 ≤ re4 (ζ c) := fun c => by
    have := (fourth_root_parts (hζ c)).2.2.1
    have := abs_nonneg (im4 (ζ c))
    constructor <;> linarith [le_abs_self (re4 (ζ c)), neg_abs_le (re4 (ζ c))]
  have him_le : ∀ c, im4 (ζ c) ≤ 1 ∧ -1 ≤ im4 (ζ c) := fun c => by
    have := (fourth_root_parts (hζ c)).2.2.1
    have := abs_nonneg (re4 (ζ c))
    constructor <;> linarith [le_abs_self (im4 (ζ c)), neg_abs_le (im4 (ζ c))]
  have hcard : ∑ _c : ι, (1 : ℤ) = n := by simp [n]
  rcases mul_eq_zero.mp hprod with h0 | h0
  · -- `Y = ±n`
    have hYn : |Y| = n := by
      rw [h0] at hsq
      have hn : 0 ≤ n := by positivity
      nlinarith [abs_nonneg Y]
    rcases abs_eq (by positivity : (0 : ℤ) ≤ n) |>.mp hYn with hy | hy
    · refine ⟨iotaOf K, fun c => eq_of_im4_eq_one ?_⟩
      have := (Finset.sum_eq_sum_iff_of_le (fun c _ => (him_le c).1)).mp
        (by rw [← hY, hy, hcard])
      exact this c (Finset.mem_univ c)
    · refine ⟨-iotaOf K, fun c => eq_of_im4_eq_neg_one ?_⟩
      have := (Finset.sum_eq_sum_iff_of_le (fun c _ => (him_le c).2)).mp
        (by rw [← hY, hy, Finset.sum_neg_distrib, hcard])
      exact (this c (Finset.mem_univ c)).symm
  · have hXn : |X| = n := by
      rw [h0] at hsq
      have hn : 0 ≤ n := by positivity
      nlinarith [abs_nonneg X]
    rcases abs_eq (by positivity : (0 : ℤ) ≤ n) |>.mp hXn with hx | hx
    · refine ⟨1, fun c => eq_of_re4_eq_one ?_⟩
      have := (Finset.sum_eq_sum_iff_of_le (fun c _ => (hre_le c).1)).mp
        (by rw [← hX, hx, hcard])
      exact this c (Finset.mem_univ c)
    · refine ⟨-1, fun c => eq_of_re4_eq_neg_one ?_⟩
      have := (Finset.sum_eq_sum_iff_of_le (fun c _ => (hre_le c).2)).mp
        (by rw [← hX, hx, Finset.sum_neg_distrib, hcard])
      exact (this c (Finset.mem_univ c)).symm

/-- The norm of the cubes is the norm. -/
theorem gaussNorm_pow_three (ζ : ι → K) (hζ : ∀ c, ζ c ^ 4 = 1) :
    gaussNorm (fun c => ζ c ^ 3) = gaussNorm ζ := by
  unfold gaussNorm
  simp only [fun c => (fourth_root_parts (hζ c)).2.2.2.1,
    fun c => (fourth_root_parts (hζ c)).2.2.2.2, Finset.sum_neg_distrib, neg_sq]

end Sums

end SymPlGH.Paper.AllGraphs
