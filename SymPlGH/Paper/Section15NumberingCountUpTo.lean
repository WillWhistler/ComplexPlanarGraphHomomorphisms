module

public import Mathlib

/-!
# The numbering projection of a list of `n` entries of a copied set, without a basis

The counting statements of the numbering projection for a list wire `Z^{⊗n}` with finitely many positions. The
elements `e_{ij}` ("the entries at `i` and `j` are equal") and `q_i` ("the entry at `i` is the point carried by the
host") are given for the positions `i, j < n` only, with relations involving at most three positions at a time
and the independence of one position, and of the host, from the earlier positions under the trace:

* `NumberingRelationsUpTo`: the relations, in a commutative `*`-algebra `R` over `ℂ` with a faithful trace `τ`;
* `numbering k = ∏_{i<j<k} (1 - e_{ij})` for `k ≤ n` (`numbering_idem`, `numbering_star`, `numbering_mul_e`);
* `trace_numbering`: `τ(h_k) = τ(1) ∏_{j<k} (1 - j/r)`, so `numbering_ne_zero`: **`h_k ≠ 0` when `k ≤ r`**;
* `numbering_mul_q_mul_q`: **`h_n q_i q_j = 0` for `i ≠ j`**;
* `numbering_mul_sum_q`: **`h_n Σ_i q_i = h_n` when `n = r`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Finset

/-- **The relations of the entries of a list of `n` positions over a copied set of `r` points**, with a host: the
elements `e i j` and `q i` for positions `i, j < n` are self-adjoint idempotents with `e i j = e j i`, the
triangle relation `e_{ac} e_{bc} = e_{ab} e_{ac}` and `q_i q_j = e_{ij} q_i`; the trace `τ` is faithful on
self-adjoint idempotents; for each `k < n` the position `k` is independent of a subalgebra containing the
`e_{ab}` with `a, b < k`: `τ(e_{ik} y) = τ(y)/r` for `i < k` and `y` in it (the normalised partial trace over the
position `k` sends `e_{ik}` to `1/r`); the host is independent of a subalgebra containing every `e_{ab}`:
`τ(q_i y) = τ(y)/r` for `y` in it. -/
structure NumberingRelationsUpTo (R : Type*) [CommRing R] [StarRing R] [Algebra ℂ R] (n r : ℕ) where
  e : ℕ → ℕ → R
  q : ℕ → R
  τ : R →ₗ[ℂ] ℂ
  e_idem : ∀ i j, i < n → j < n → e i j * e i j = e i j
  e_star : ∀ i j, i < n → j < n → star (e i j) = e i j
  e_symm : ∀ i j, i < n → j < n → e i j = e j i
  e_tri : ∀ a b c, a < n → b < n → c < n → e a c * e b c = e a b * e a c
  q_idem : ∀ i, i < n → q i * q i = q i
  q_star : ∀ i, i < n → star (q i) = q i
  q_mul : ∀ i j, i < n → j < n → i ≠ j → q i * q j = e i j * q i
  faithful : ∀ p : R, p * p = p → star p = p → τ p = 0 → p = 0
  sub : ℕ → Subalgebra ℂ R
  e_mem : ∀ a b k, a < k → b < k → k < n → e a b ∈ sub k
  trace_e : ∀ i k, i < k → k < n → ∀ y ∈ sub k, τ (e i k * y) = (r : ℂ)⁻¹ * τ y
  subH : Subalgebra ℂ R
  e_memH : ∀ a b, a < n → b < n → e a b ∈ subH
  trace_q : ∀ i, i < n → ∀ y ∈ subH, τ (q i * y) = (r : ℂ)⁻¹ * τ y

namespace NumberingRelationsUpTo

variable {R : Type*} [CommRing R] [StarRing R] [Algebra ℂ R] {n r : ℕ} (N : NumberingRelationsUpTo R n r)

/-- **The numbering projection** `h_k = ∏_{i<j<k} (1 - e_{ij})`: the first `k` entries are distinct. -/
def numbering (k : ℕ) : R := ∏ j ∈ range k, ∏ i ∈ range j, (1 - N.e i j)

theorem numbering_zero : N.numbering 0 = 1 := by simp [numbering]

theorem numbering_succ (k : ℕ) :
    N.numbering (k + 1) = N.numbering k * ∏ i ∈ range k, (1 - N.e i k) := by
  simp [numbering, prod_range_succ]

theorem one_sub_e_idem {i j : ℕ} (hi : i < n) (hj : j < n) : (1 - N.e i j) * (1 - N.e i j) = 1 - N.e i j := by
  have h := N.e_idem i j hi hj
  linear_combination h

theorem prod_idem {ι : Type*} (s : Finset ι) (f : ι → R) (hf : ∀ i ∈ s, f i * f i = f i) :
    (∏ i ∈ s, f i) * (∏ i ∈ s, f i) = ∏ i ∈ s, f i := by
  rw [← prod_mul_distrib]
  exact prod_congr rfl hf

theorem numbering_idem {k : ℕ} (hk : k ≤ n) : N.numbering k * N.numbering k = N.numbering k := by
  unfold numbering
  refine prod_idem _ _ fun j hj => prod_idem _ _ fun i hi => N.one_sub_e_idem ?_ ?_
  · exact ((mem_range.mp hi).trans (mem_range.mp hj)).trans_le hk
  · exact (mem_range.mp hj).trans_le hk

theorem numbering_star {k : ℕ} (hk : k ≤ n) : star (N.numbering k) = N.numbering k := by
  unfold numbering
  rw [star_prod]
  refine prod_congr rfl fun j hj => ?_
  rw [star_prod]
  refine prod_congr rfl fun i hi => ?_
  rw [star_sub, star_one, N.e_star i j (((mem_range.mp hi).trans (mem_range.mp hj)).trans_le hk)
    ((mem_range.mp hj).trans_le hk)]

/-- `h_k` kills `e_{ij}` for `i < j < k ≤ n`. -/
theorem numbering_mul_e {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k ≤ n) : N.numbering k * N.e i j = 0 := by
  unfold numbering
  rw [← prod_erase_mul _ _ (mem_range.mpr hjk), ← prod_erase_mul _ _ (mem_range.mpr hij), mul_assoc,
    mul_assoc]
  have : (1 - N.e i j) * N.e i j = 0 := by
    have h := N.e_idem i j ((hij.trans hjk).trans_le hk) (hjk.trans_le hk)
    linear_combination -h
  rw [this, mul_zero, mul_zero]

theorem numbering_mul_e' {i j k : ℕ} (hij : i ≠ j) (hi : i < k) (hj : j < k) (hk : k ≤ n) :
    N.numbering k * N.e i j = 0 := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact N.numbering_mul_e h hj hk
  · rw [N.e_symm i j (hi.trans_le hk) (hj.trans_le hk)]; exact N.numbering_mul_e h hi hk

/-- Under `h_k`, the product of the factors of the new position is one minus the sum of its equalities. -/
theorem numbering_mul_prod {k : ℕ} (hk : k < n) (s : Finset ℕ) (hs : ∀ i ∈ s, i < k) :
    N.numbering k * ∏ i ∈ s, (1 - N.e i k) = N.numbering k * (1 - ∑ i ∈ s, N.e i k) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, sum_insert hj, mul_left_comm, ih fun i hi => hs i (mem_insert_of_mem hi)]
    have hz : ∀ i ∈ s, N.numbering k * (N.e i k * N.e j k) = 0 := fun i hi => by
      have hik := hs i (mem_insert_of_mem hi)
      have hjk := hs j (mem_insert_self j s)
      rw [N.e_tri i j k (hik.trans hk) (hjk.trans hk) hk, ← mul_assoc,
        N.numbering_mul_e' (by rintro rfl; exact hj hi) hik hjk hk.le, zero_mul]
    have hsum : N.numbering k * ((∑ i ∈ s, N.e i k) * N.e j k) = 0 := by
      rw [sum_mul, mul_sum]
      exact sum_eq_zero hz
    linear_combination hsum

theorem numbering_mem {k : ℕ} (hk : k < n) : N.numbering k ∈ N.sub k := by
  unfold numbering
  refine Subalgebra.prod_mem _ fun j hj => Subalgebra.prod_mem _ fun i hi => ?_
  exact Subalgebra.sub_mem _ (Subalgebra.one_mem _)
    (N.e_mem i j k ((mem_range.mp hi).trans (mem_range.mp hj)) (mem_range.mp hj) hk)

theorem numbering_memH {k : ℕ} (hk : k ≤ n) : N.numbering k ∈ N.subH := by
  unfold numbering
  exact Subalgebra.prod_mem _ fun j hj => Subalgebra.prod_mem _ fun i hi =>
    Subalgebra.sub_mem _ (Subalgebra.one_mem _)
      (N.e_memH i j (((mem_range.mp hi).trans (mem_range.mp hj)).trans_le hk) ((mem_range.mp hj).trans_le hk))

/-- **The trace of the numbering projection**: `τ(h_{k+1}) = (1 - k/r) τ(h_k)` for `k < n`. -/
theorem trace_numbering_succ {k : ℕ} (hk : k < n) :
    N.τ (N.numbering (k + 1)) = (1 - (k : ℂ) * (r : ℂ)⁻¹) * N.τ (N.numbering k) := by
  rw [numbering_succ, N.numbering_mul_prod hk (range k) fun i hi => mem_range.mp hi, mul_sub, mul_one,
    map_sub, mul_sum, map_sum]
  have hi : ∀ i ∈ range k, N.τ (N.numbering k * N.e i k) = (r : ℂ)⁻¹ * N.τ (N.numbering k) := fun i hi => by
    rw [mul_comm, N.trace_e i k (mem_range.mp hi) hk _ (N.numbering_mem hk)]
  rw [sum_congr rfl hi, sum_const, card_range, nsmul_eq_mul]
  ring

theorem trace_numbering {k : ℕ} (hk : k ≤ n) :
    N.τ (N.numbering k) = (∏ j ∈ range k, (1 - (j : ℂ) * (r : ℂ)⁻¹)) * N.τ 1 := by
  induction k with
  | zero => simp [numbering_zero]
  | succ k ih => rw [N.trace_numbering_succ (by omega), ih (by omega), prod_range_succ]; ring

theorem trace_one_ne_zero [Nontrivial R] : N.τ 1 ≠ 0 := fun h =>
  one_ne_zero (N.faithful 1 (mul_one 1) (star_one R) h)

/-- **The numbering projection is not zero** when there are at most as many positions as points. -/
theorem numbering_ne_zero [Nontrivial R] {k : ℕ} (hkn : k ≤ n) (hk : k ≤ r) : N.numbering k ≠ 0 := by
  intro h0
  have h := N.trace_numbering hkn
  rw [h0, map_zero] at h
  have hr : (r : ℂ) ≠ 0 := by
    have : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h' | h'
      · subst h'
        rcases Nat.eq_zero_or_pos k with h'' | h''
        · subst h''; simp [numbering_zero] at h0
        · omega
      · exact h'
    exact_mod_cast this.ne'
  have hprod : ∏ j ∈ range k, (1 - (j : ℂ) * (r : ℂ)⁻¹) ≠ 0 := by
    rw [prod_ne_zero_iff]
    intro j hj hzero
    have hj' : (j : ℂ) = r := by
      field_simp at hzero
      linear_combination -hzero
    have : j = r := by exact_mod_cast hj'
    have := mem_range.mp hj
    omega
  exact mul_ne_zero hprod N.trace_one_ne_zero h.symm

/-- **Distinct positions do not carry the same point**: `h_n q_i q_j = 0` for `i ≠ j < n`. -/
theorem numbering_mul_q_mul_q {i j : ℕ} (hij : i ≠ j) (hi : i < n) (hj : j < n) :
    N.numbering n * (N.q i * N.q j) = 0 := by
  rw [N.q_mul i j hi hj hij, ← mul_assoc, N.numbering_mul_e' hij hi hj le_rfl, zero_mul]

/-- **The marks of a list of distinct entries exhaust the points**: `h_n Σ_{i<n} q_i = h_n` when `n = r`. -/
theorem numbering_mul_sum_q (hn : n = r) (hr : 0 < r) :
    N.numbering n * ∑ i ∈ range n, N.q i = N.numbering n := by
  set h := N.numbering n with hh
  set Q := ∑ i ∈ range n, N.q i with hQ
  have hQQ : h * (Q * Q) = h * Q := by
    rw [hQ, sum_mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum, ← sum_erase_add _ _ hi, N.q_idem i (mem_range.mp hi)]
    have : ∑ j ∈ (range n).erase i, h * (N.q i * N.q j) = 0 :=
      sum_eq_zero fun j hj => N.numbering_mul_q_mul_q (Ne.symm (ne_of_mem_erase hj)) (mem_range.mp hi)
        (mem_range.mp (mem_of_mem_erase hj))
    rw [this, zero_add]
  have hidem : (h - h * Q) * (h - h * Q) = h - h * Q := by
    have h2 := N.numbering_idem (k := n) le_rfl
    rw [← hh] at h2
    linear_combination (1 - 2 * Q + Q * Q) * h2 + hQQ
  have hstar : star (h - h * Q) = h - h * Q := by
    rw [star_sub, star_mul, hh, N.numbering_star le_rfl, hQ, star_sum]
    rw [sum_congr rfl fun i hi => N.q_star i (mem_range.mp hi)]
    ring
  have hτ : N.τ (h - h * Q) = 0 := by
    rw [map_sub, hQ, mul_sum, map_sum]
    have hi : ∀ i ∈ range n, N.τ (h * N.q i) = (r : ℂ)⁻¹ * N.τ h := fun i hi => by
      rw [mul_comm, N.trace_q i (mem_range.mp hi) _ (N.numbering_memH le_rfl)]
    rw [sum_congr rfl hi, sum_const, card_range, nsmul_eq_mul, show (n : ℂ) = r by exact_mod_cast hn, ← mul_assoc,
      mul_inv_cancel₀ (by exact_mod_cast hr.ne' : (r : ℂ) ≠ 0), one_mul, sub_self]
  have h0 := N.faithful _ hidem hstar hτ
  linear_combination -h0

end NumberingRelationsUpTo

end SymPlGH.Paper.Section15
