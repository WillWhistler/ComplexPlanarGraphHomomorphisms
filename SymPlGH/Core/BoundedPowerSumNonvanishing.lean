module

public import SymPlGH.Core.Finite.FinitePowerSums

/-!
# A bounded nonvanishing power sum

The Vandermonde argument needs only as many positive moments as
there are distinct nonzero bases. This is the algebraic step in
Liu–Meng, arXiv:2608.14845, Lemma 8.2: a nonempty collection of
nonzero row products cannot have all of its first `d` power sums
vanish when it has at most `d` entries.
-/

@[expose] public section

namespace SymPlGH

open scoped Matrix

universe u

/-- The first `S.card` positive power sums distinguish nonzero bases
and recover their coefficients. -/
theorem coeff_eq_zero_of_bounded_powerSums_eq_zero
    {K : Type u} [Field K] (S : Finset K) (coeff : K → K)
    (hnonzero : ∀ x ∈ S, x ≠ 0)
    (hsum : ∀ m : ℕ, 0 < m → m ≤ S.card →
      ∑ x ∈ S, coeff x * x ^ m = 0) :
    ∀ x ∈ S, coeff x = 0 := by
  classical
  let n := S.card
  let e := S.equivFin
  let value : Fin n → K := fun i => (e.symm i).1
  have value_injective : Function.Injective value := by
    intro i j hij
    exact e.symm.injective (Subtype.val_injective hij)
  have sum_equiv (f : K → K) :
      ∑ x ∈ S, f x = ∑ i : Fin n, f (value i) := by
    conv_lhs => rw [← S.sum_coe_sort f]
    exact Fintype.sum_equiv e (fun x => f x.1)
      (fun i => f (value i)) (fun x => by simp [value])
  have hvan : ∀ i : Fin n,
      ∑ j : Fin n, (coeff (value j) * value j) *
        value j ^ (i : ℕ) = 0 := by
    intro i
    have h := hsum (i.val + 1) (by omega) (by omega)
    rw [sum_equiv] at h
    simpa only [pow_succ', mul_assoc] using h
  have hcoeff := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
    value_injective hvan
  intro x hx
  let i : Fin n := e ⟨x, hx⟩
  have hvalue : value i = x := by simp [value, i]
  have hzero := congrFun hcoeff i
  simp only [Pi.zero_apply] at hzero
  rw [hvalue] at hzero
  exact (mul_eq_zero.mp hzero).resolve_right (hnonzero x hx)

/-- A nonempty multiset of nonzero elements over a characteristic-zero
field has a nonzero power sum at an exponent between one and the
number of entries. Multiplicities are counted with their natural
coefficients. -/
theorem exists_nonzero_powerSum_le_card
    {K : Type u} [Field K] [CharZero K]
    (roots : Multiset K)
    (hnonzero : ∀ x ∈ roots, x ≠ 0)
    (hne : roots ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ m ≤ roots.card ∧
      (roots.map (· ^ m)).sum ≠ 0 := by
  classical
  by_contra hnone
  let S := roots.toFinset
  have hsum : ∀ m : ℕ, 0 < m → m ≤ S.card →
      ∑ x ∈ S, (roots.count x : K) * x ^ m = 0 := by
    intro m hm hbound
    have hzero : (roots.map (· ^ m)).sum = 0 := by
      by_contra hsumNe
      exact hnone ⟨m, hm,
        hbound.trans roots.toFinset_card_le, hsumNe⟩
    rw [Finset.sum_multiset_map_count] at hzero
    simpa only [nsmul_eq_mul] using hzero
  have hcoeff := coeff_eq_zero_of_bounded_powerSums_eq_zero
    S (fun x => (roots.count x : K))
    (by
      intro x hx
      exact hnonzero x (Multiset.mem_toFinset.mp hx))
    hsum
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
  have hxS : x ∈ S := Multiset.mem_toFinset.mpr hx
  exact (Nat.cast_ne_zero.mpr
    (Multiset.count_ne_zero.mpr hx)) (hcoeff x hxS)

/-- For a nonempty finite index set with nonzero values, one of its
first `B.card` positive power sums is nonzero. Repeated values are
allowed. -/
theorem exists_nonzero_finset_powerSum_le_card
    {K : Type u} [Field K] [CharZero K]
    {ι : Type*} (B : Finset ι) (value : ι → K)
    (hB : B.Nonempty)
    (hnonzero : ∀ i ∈ B, value i ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ m ≤ B.card ∧
      (∑ i ∈ B, value i ^ m) ≠ 0 := by
  classical
  let roots : Multiset K := B.val.map value
  have hrootsNonzero : ∀ x ∈ roots, x ≠ 0 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hx
    exact hnonzero i (Finset.mem_val.mp hi)
  have hrootsNe : roots ≠ 0 := by
    intro hzero
    obtain ⟨i, hi⟩ := hB
    have hmem : value i ∈ roots :=
      Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr hi, rfl⟩
    simp only [hzero] at hmem
    simpa using hmem
  obtain ⟨m, hm, hbound, hsum⟩ :=
    exists_nonzero_powerSum_le_card roots
      hrootsNonzero hrootsNe
  refine ⟨m, hm, ?_, ?_⟩
  · simpa only [roots, Multiset.card_map,
      Finset.card_def] using hbound
  · simpa only [roots, Multiset.map_map,
      Function.comp_def, Finset.sum] using hsum

/-- If the same positive power makes two rows proportional on a
common support, their ratios relative to one anchor are torsion of
order dividing that power. -/
theorem relative_row_ratio_pow_eq_one_of_power_proportional
    {K : Type u} [Field K]
    {ι : Type*} (B : Finset ι)
    (first second : ι → K)
    (anchor : ι) (hanchor : anchor ∈ B)
    (hfirst : ∀ i ∈ B, first i ≠ 0)
    (hsecond : ∀ i ∈ B, second i ≠ 0)
    (m : ℕ) (scalar : K)
    (hproportional : ∀ i ∈ B,
      second i ^ m = scalar * first i ^ m) :
    ∀ i ∈ B,
      ((second i / first i) /
        (second anchor / first anchor)) ^ m = 1 := by
  have hratio (i : ι) (hi : i ∈ B) :
      (second i / first i) ^ m = scalar := by
    rw [div_pow, hproportional i hi]
    simp [hfirst i hi]
  have hscalar : scalar ≠ 0 := by
    rw [← hratio anchor hanchor]
    exact pow_ne_zero m
      (div_ne_zero (hsecond anchor hanchor)
        (hfirst anchor hanchor))
  intro i hi
  rw [div_pow, hratio i hi, hratio anchor hanchor]
  exact div_self hscalar

end SymPlGH
