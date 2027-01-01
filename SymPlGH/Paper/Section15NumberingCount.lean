module

public import Mathlib

/-!
# The numbering projection of a list of entries of a copied set, without a basis

The algebra of a list wire `Z^{⊗n}` over the centre `Z` of the vacuum, with a host beside it, contains the
elements `e_{ij}` ("the entries at `i` and `j` are equal") and the marks `q_i` ("the entry at `i` is the point
carried by the host"). Read in the super fibre, `Z` is the copying structure of a set of `r` points, `e_{ij}` is
the indicator of `u(i) = u(j)` on the lists `u`, and `q_i` pairs the entry at `i` with the host. This file proves
the counting statements about them from relations that involve at most three positions at a time, and from two
conditional expectations (the normalised partial traces over one position and over the host), with no basis of
the lists:

* `NumberingRelations`: the relations, in a commutative `*`-algebra `R` over `ℂ` with a faithful trace `τ`;
* `numbering k = ∏_{i<j<k} (1 - e_{ij})`, the projection onto the lists whose first `k` entries are distinct
  (`numbering_idem`, `numbering_star`, `numbering_mul_e`);
* `trace_numbering`: `τ(h_k) = τ(1) ∏_{j<k} (1 - j/r)`, so `numbering_ne_zero`: **`h_n ≠ 0` when `n ≤ r`**;
* `numbering_mul_q_mul_q`: **`h_n q_i q_j = 0` for `i ≠ j`**;
* `numbering_mul_sum_q`: **`h_n Σ_i q_i = h_n` when `n = r`** (each of the `r` points is the entry of exactly one
  position of a list of distinct entries).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Finset

/-- **The relations of the entries of a list over a copied set of `r` points**, with a host. The elements `e i j`
(equal entries at `i` and `j`) and `q i` (the entry at `i` paired with the host) are self-adjoint idempotents with
`e i j = e j i`, the triangle relation `e_{ac} e_{bc} = e_{ab} e_{ac}` and `q_i q_j = e_{ij} q_i`. The trace `τ` is
faithful on self-adjoint idempotents. For each `k` the normalised partial trace `E k` over the position `k` is a
conditional expectation onto a subalgebra containing the `e_{ab}` with `a, b < k`, and it sends `e_{ik}` (`i < k`)
to `1/r`; the normalised partial trace `EH` over the host is a conditional expectation onto a subalgebra containing
every `e_{ab}`, and it sends `q_i` to `1/r`. -/
structure NumberingRelations (R : Type*) [CommRing R] [StarRing R] [Algebra ℂ R] (r : ℕ) where
  e : ℕ → ℕ → R
  q : ℕ → R
  τ : R →ₗ[ℂ] ℂ
  e_idem : ∀ i j, e i j * e i j = e i j
  e_star : ∀ i j, star (e i j) = e i j
  e_symm : ∀ i j, e i j = e j i
  e_tri : ∀ a b c, e a c * e b c = e a b * e a c
  q_idem : ∀ i, q i * q i = q i
  q_star : ∀ i, star (q i) = q i
  q_mul : ∀ i j, i ≠ j → q i * q j = e i j * q i
  faithful : ∀ p : R, p * p = p → star p = p → τ p = 0 → p = 0
  sub : ℕ → Subalgebra ℂ R
  e_mem : ∀ a b k, a < k → b < k → e a b ∈ sub k
  E : ℕ → R →ₗ[ℂ] R
  τ_E : ∀ k x, τ (E k x) = τ x
  E_mul : ∀ k x y, x ∈ sub k → E k (x * y) = x * E k y
  E_e : ∀ i k, i < k → E k (e i k) = algebraMap ℂ R ((r : ℂ)⁻¹)
  subH : Subalgebra ℂ R
  e_memH : ∀ a b, e a b ∈ subH
  EH : R →ₗ[ℂ] R
  τ_EH : ∀ x, τ (EH x) = τ x
  EH_mul : ∀ x y, x ∈ subH → EH (x * y) = x * EH y
  EH_q : ∀ i, EH (q i) = algebraMap ℂ R ((r : ℂ)⁻¹)

namespace NumberingRelations

variable {R : Type*} [CommRing R] [StarRing R] [Algebra ℂ R] {r : ℕ} (N : NumberingRelations R r)

/-- **The numbering projection** `h_k = ∏_{i<j<k} (1 - e_{ij})`: the first `k` entries are distinct. -/
def numbering (k : ℕ) : R := ∏ j ∈ range k, ∏ i ∈ range j, (1 - N.e i j)

theorem numbering_zero : N.numbering 0 = 1 := by simp [numbering]

theorem numbering_succ (k : ℕ) :
    N.numbering (k + 1) = N.numbering k * ∏ i ∈ range k, (1 - N.e i k) := by
  simp [numbering, prod_range_succ]

theorem one_sub_e_idem (i j : ℕ) : (1 - N.e i j) * (1 - N.e i j) = 1 - N.e i j := by
  have h := N.e_idem i j
  linear_combination h

theorem prod_idem {ι : Type*} (s : Finset ι) (f : ι → R) (hf : ∀ i ∈ s, f i * f i = f i) :
    (∏ i ∈ s, f i) * (∏ i ∈ s, f i) = ∏ i ∈ s, f i := by
  rw [← prod_mul_distrib]
  exact prod_congr rfl hf

theorem numbering_idem (k : ℕ) : N.numbering k * N.numbering k = N.numbering k := by
  unfold numbering
  refine prod_idem _ _ fun j _ => prod_idem _ _ fun i _ => N.one_sub_e_idem i j

theorem numbering_star (k : ℕ) : star (N.numbering k) = N.numbering k := by
  unfold numbering
  rw [star_prod]
  refine prod_congr rfl fun j _ => ?_
  rw [star_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [star_sub, star_one, N.e_star]

/-- `h_k` kills `e_{ij}` for `i < j < k`. -/
theorem numbering_mul_e {i j k : ℕ} (hij : i < j) (hjk : j < k) : N.numbering k * N.e i j = 0 := by
  unfold numbering
  rw [← prod_erase_mul _ _ (mem_range.mpr hjk), ← prod_erase_mul _ _ (mem_range.mpr hij), mul_assoc,
    mul_assoc]
  have : (1 - N.e i j) * N.e i j = 0 := by
    have h := N.e_idem i j
    linear_combination -h
  rw [this, mul_zero, mul_zero]

theorem numbering_mul_e' {i j k : ℕ} (hij : i ≠ j) (hi : i < k) (hj : j < k) : N.numbering k * N.e i j = 0 := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact N.numbering_mul_e h hj
  · rw [N.e_symm]; exact N.numbering_mul_e h hi

/-- Under `h_k`, the product of the factors of the new position is one minus the sum of its equalities. -/
theorem numbering_mul_prod (k : ℕ) (s : Finset ℕ) (hs : ∀ i ∈ s, i < k) :
    N.numbering k * ∏ i ∈ s, (1 - N.e i k) = N.numbering k * (1 - ∑ i ∈ s, N.e i k) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, sum_insert hj, mul_left_comm, ih fun i hi => hs i (mem_insert_of_mem hi)]
    have hz : ∀ i ∈ s, N.numbering k * (N.e i k * N.e j k) = 0 := fun i hi => by
      rw [N.e_tri, ← mul_assoc, N.numbering_mul_e' (by rintro rfl; exact hj hi) (hs i (mem_insert_of_mem hi))
        (hs j (mem_insert_self j s)), zero_mul]
    have hsum : N.numbering k * ((∑ i ∈ s, N.e i k) * N.e j k) = 0 := by
      rw [sum_mul, mul_sum]
      exact sum_eq_zero hz
    linear_combination hsum

theorem numbering_mem (k : ℕ) : N.numbering k ∈ N.sub k := by
  unfold numbering
  refine Subalgebra.prod_mem _ fun j hj => Subalgebra.prod_mem _ fun i hi => ?_
  exact Subalgebra.sub_mem _ (Subalgebra.one_mem _)
    (N.e_mem i j k ((mem_range.mp hi).trans (mem_range.mp hj)) (mem_range.mp hj))

theorem numbering_memH (k : ℕ) : N.numbering k ∈ N.subH := by
  unfold numbering
  exact Subalgebra.prod_mem _ fun j _ => Subalgebra.prod_mem _ fun i _ =>
    Subalgebra.sub_mem _ (Subalgebra.one_mem _) (N.e_memH i j)

theorem τ_algebraMap_mul (c : ℂ) (x : R) : N.τ (x * algebraMap ℂ R c) = c * N.τ x := by
  rw [mul_comm, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]

/-- **The trace of the numbering projection**: `τ(h_{k+1}) = (1 - k/r) τ(h_k)`. -/
theorem trace_numbering_succ (k : ℕ) :
    N.τ (N.numbering (k + 1)) = (1 - (k : ℂ) * (r : ℂ)⁻¹) * N.τ (N.numbering k) := by
  rw [numbering_succ, N.numbering_mul_prod k (range k) fun i hi => mem_range.mp hi, mul_sub, mul_one,
    map_sub, mul_sum, map_sum]
  have hi : ∀ i ∈ range k, N.τ (N.numbering k * N.e i k) = (r : ℂ)⁻¹ * N.τ (N.numbering k) := fun i hi => by
    rw [← N.τ_E k, N.E_mul k _ _ (N.numbering_mem k), N.E_e i k (mem_range.mp hi), N.τ_algebraMap_mul]
  rw [sum_congr rfl hi, sum_const, card_range, nsmul_eq_mul]
  ring

theorem trace_numbering (k : ℕ) :
    N.τ (N.numbering k) = (∏ j ∈ range k, (1 - (j : ℂ) * (r : ℂ)⁻¹)) * N.τ 1 := by
  induction k with
  | zero => simp [numbering_zero]
  | succ k ih => rw [trace_numbering_succ, ih, prod_range_succ]; ring

theorem trace_one_ne_zero [Nontrivial R] : N.τ 1 ≠ 0 := fun h =>
  one_ne_zero (N.faithful 1 (mul_one 1) (star_one R) h)

/-- **The numbering projection is not zero** when there are at most as many positions as points. -/
theorem numbering_ne_zero [Nontrivial R] {k : ℕ} (hk : k ≤ r) : N.numbering k ≠ 0 := by
  intro h0
  have h := N.trace_numbering k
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
theorem numbering_mul_q_mul_q {n i j : ℕ} (hij : i ≠ j) (hi : i < n) (hj : j < n) :
    N.numbering n * (N.q i * N.q j) = 0 := by
  rw [N.q_mul i j hij, ← mul_assoc, N.numbering_mul_e' hij hi hj, zero_mul]

/-- **The marks of a list of distinct entries exhaust the points**: `h_n Σ_{i<n} q_i = h_n` when `n = r`. -/
theorem numbering_mul_sum_q {n : ℕ} (hn : n = r) (hr : 0 < r) :
    N.numbering n * ∑ i ∈ range n, N.q i = N.numbering n := by
  set h := N.numbering n with hh
  set Q := ∑ i ∈ range n, N.q i with hQ
  have hQQ : h * (Q * Q) = h * Q := by
    rw [hQ, sum_mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum, ← sum_erase_add _ _ hi, N.q_idem]
    have : ∑ j ∈ (range n).erase i, h * (N.q i * N.q j) = 0 :=
      sum_eq_zero fun j hj => N.numbering_mul_q_mul_q (Ne.symm (ne_of_mem_erase hj)) (mem_range.mp hi)
        (mem_range.mp (mem_of_mem_erase hj))
    rw [this, zero_add]
  have hidem : (h - h * Q) * (h - h * Q) = h - h * Q := by
    have h2 := N.numbering_idem n
    rw [← hh] at h2
    linear_combination (1 - 2 * Q + Q * Q) * h2 + hQQ
  have hstar : star (h - h * Q) = h - h * Q := by
    rw [star_sub, star_mul, hh, N.numbering_star, hQ, star_sum]
    simp only [N.q_star]
    ring
  have hτ : N.τ (h - h * Q) = 0 := by
    rw [map_sub, hQ, mul_sum, map_sum]
    have hi : ∀ i ∈ range n, N.τ (h * N.q i) = (r : ℂ)⁻¹ * N.τ h := fun i _ => by
      rw [← N.τ_EH, N.EH_mul _ _ (N.numbering_memH n), N.EH_q i, N.τ_algebraMap_mul]
    rw [sum_congr rfl hi, sum_const, card_range, nsmul_eq_mul, hn, ← mul_assoc,
      mul_inv_cancel₀ (by exact_mod_cast hr.ne' : (r : ℂ) ≠ 0), one_mul, sub_self]
  have h0 := N.faithful _ hidem hstar hτ
  linear_combination -h0

end NumberingRelations

end SymPlGH.Paper.Section15
