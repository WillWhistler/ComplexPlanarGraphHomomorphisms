module

public import SymPlGH.Paper.Section46MatchgateCyclesDefs
public import SymPlGH.FiniteType.TraceGap
public import SymPlGH.Core.BoundedPowerSumNonvanishing

/-!
# Corollary 46.8: from the lemma to the spectrum of `M`

The first step of the proof of Corollary 46.8 (`coro:46.no-matchgates`), from
Lemma 46.7 (`lemm:46.matchgate-cycles`).

* `nonzeroSpectrum A`: the nonzero eigenvalues of a complex square matrix, with algebraic
  multiplicities (the nonzero roots of its characteristic polynomial).
* `trace_pow_eq_sum_nonzeroSpectrum`: for `k ≥ 1`, `tr (A^k)` is the sum of the `k`-th powers of
  the nonzero eigenvalues.
* `multiset_eq_of_powerSum_eq`: two finite multisets of nonzero complex numbers whose power sums
  agree for all large `k` are equal.
* `nonzeroSpectrum_eq_of_trace_pow_eq`: if `tr (A^k) = tr (B^k)` for all large `k`, then `A` and
  `B` have the same nonzero eigenvalues with multiplicities.
* `nonzeroSpectrum_of_productFormSpectrum`: the product form of Lemma 46.7, read on
  the nonzero eigenvalues: none, or the multiset `{c ∏_{i ∈ S} t_i : S ⊆ {1, …, m}}`.
* `powerOfTwoReciprocal_productMultiset`: that multiset has `2^m` members and is invariant under
  `λ ↦ κ/λ` with `κ = c² t_1 ⋯ t_m` (`S ↦` complement).
* `nonzeroSpectrum_of_trace_pow_eq_productForm`: the first step of the corollary. If
  `tr (M^k) = tr (B^k)` for all large `k` and `B` has a spectrum of product form, then `M` has no
  nonzero eigenvalue, or the number of its nonzero eigenvalues is a power of two and their multiset
  is invariant under `λ ↦ κ/λ` for some `κ ≠ 0`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.MatchgateCycles

open Matrix Polynomial

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The nonzero eigenvalues of `A`, with algebraic multiplicities: the nonzero roots of the
characteristic polynomial. -/
def nonzeroSpectrum (A : Matrix n n ℂ) : Multiset ℂ := A.charpoly.roots.filter (· ≠ 0)

/-- The multiset `{c ∏_{i ∈ S} t_i : S ⊆ {1, …, m}}`. -/
def productMultiset {m : ℕ} (c : ℂ) (t : Fin m → ℂ) : Multiset ℂ :=
  (Finset.univ : Finset (Finset (Fin m))).val.map fun S => c * ∏ i ∈ S, t i

/-- The property of Corollary 46.8: the number of members is a power of two, and the
multiset is invariant under `λ ↦ κ/λ` for some `κ ≠ 0`. -/
def PowerOfTwoReciprocal (s : Multiset ℂ) : Prop :=
  (∃ m : ℕ, Multiset.card s = 2 ^ m) ∧ ∃ κ : ℂ, κ ≠ 0 ∧ s.map (fun x => κ / x) = s

theorem mem_nonzeroSpectrum_ne_zero (A : Matrix n n ℂ) {x : ℂ} (hx : x ∈ nonzeroSpectrum A) :
    x ≠ 0 :=
  (Multiset.mem_filter.mp hx).2

/-- For `k ≥ 1`, `tr (A^k)` is the sum of the `k`-th powers of the nonzero eigenvalues. -/
theorem trace_pow_eq_sum_nonzeroSpectrum (A : Matrix n n ℂ) {k : ℕ} (hk : k ≠ 0) :
    (A ^ k).trace = ((nonzeroSpectrum A).map (· ^ k)).sum := by
  rw [SymPlGH.FiniteType.trace_pow_eq_sum_roots, nonzeroSpectrum]
  conv_lhs => rw [← Multiset.filter_add_not (fun x : ℂ => x ≠ 0) A.charpoly.roots]
  rw [Multiset.map_add, Multiset.sum_add]
  have hz : ((A.charpoly.roots.filter fun x : ℂ => ¬x ≠ 0).map (· ^ k)).sum = 0 := by
    apply Multiset.sum_eq_zero
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    have h0 : x = 0 := not_not.mp (Multiset.mem_filter.mp hx).2
    simp [h0, hk]
  rw [hz, add_zero]

/-- A power sum of a multiset, as a sum over a finite set containing its support. -/
theorem sum_map_pow_eq_sum_count (u : Multiset ℂ) (S : Finset ℂ) (hS : ∀ x ∈ u, x ∈ S)
    (k : ℕ) : (u.map (· ^ k)).sum = ∑ x ∈ S, (u.count x : ℂ) * x ^ k := by
  classical
  rw [Finset.sum_multiset_map_count]
  simp only [nsmul_eq_mul]
  apply Finset.sum_subset
  · intro x hx
    exact hS x (Multiset.mem_toFinset.mp hx)
  · intro x _ hx
    rw [Multiset.count_eq_zero.mpr (fun h => hx (Multiset.mem_toFinset.mpr h))]
    simp

/-- Two finite multisets of nonzero complex numbers whose power sums agree for all `k ≥ k₀` are
equal. -/
theorem multiset_eq_of_powerSum_eq {s t : Multiset ℂ} (hs : ∀ x ∈ s, x ≠ 0)
    (ht : ∀ x ∈ t, x ≠ 0) (k₀ : ℕ)
    (h : ∀ k, k₀ ≤ k → (s.map (· ^ k)).sum = (t.map (· ^ k)).sum) : s = t := by
  classical
  set S : Finset ℂ := (s + t).toFinset with hSdef
  have hsS : ∀ x ∈ s, x ∈ S := fun x hx => Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl hx))
  have htS : ∀ x ∈ t, x ∈ S := fun x hx => Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inr hx))
  have hS0 : ∀ x ∈ S, x ≠ 0 := by
    intro x hx
    rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp hx) with h' | h'
    · exact hs x h'
    · exact ht x h'
  have hcoeff := SymPlGH.coeff_eq_zero_of_bounded_powerSums_eq_zero S
    (fun x => ((s.count x : ℂ) - t.count x) * x ^ k₀) hS0 (by
      intro m hm _
      have e := h (k₀ + m) (by omega)
      rw [sum_map_pow_eq_sum_count s S hsS, sum_map_pow_eq_sum_count t S htS] at e
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at e
      rw [← e]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [pow_add]
      ring)
  ext a
  by_cases ha : a ∈ S
  · have h1 := hcoeff a ha
    have h2 : (s.count a : ℂ) - t.count a = 0 :=
      (mul_eq_zero.mp h1).resolve_right (pow_ne_zero _ (hS0 a ha))
    exact_mod_cast sub_eq_zero.mp h2
  · rw [Multiset.count_eq_zero.mpr (fun h' => ha (hsS a h')),
      Multiset.count_eq_zero.mpr (fun h' => ha (htS a h'))]

/-- If the traces of the powers of `A` are, for all `k ≥ k₀`, the power sums of a multiset `D` of
nonzero numbers, then `D` is the multiset of nonzero eigenvalues of `A`. -/
theorem nonzeroSpectrum_eq_of_trace_pow_eq_sum (A : Matrix n n ℂ) (D : Multiset ℂ)
    (hD : ∀ x ∈ D, x ≠ 0) (k₀ : ℕ) (h : ∀ k, k₀ ≤ k → (A ^ k).trace = (D.map (· ^ k)).sum) :
    nonzeroSpectrum A = D :=
  multiset_eq_of_powerSum_eq (fun _ hx => mem_nonzeroSpectrum_ne_zero A hx) hD (k₀ + 1)
    fun k hk => by rw [← trace_pow_eq_sum_nonzeroSpectrum A (by omega), h k (by omega)]

/-- If `tr (A^k) = tr (B^k)` for all `k ≥ k₀`, then `A` and `B` have the same nonzero eigenvalues
with algebraic multiplicities. -/
theorem nonzeroSpectrum_eq_of_trace_pow_eq {p : Type} [Fintype p] [DecidableEq p]
    (A : Matrix n n ℂ) (B : Matrix p p ℂ) (k₀ : ℕ)
    (h : ∀ k, k₀ ≤ k → (A ^ k).trace = (B ^ k).trace) :
    nonzeroSpectrum A = nonzeroSpectrum B :=
  nonzeroSpectrum_eq_of_trace_pow_eq_sum A _ (fun _ hx => mem_nonzeroSpectrum_ne_zero B hx)
    (k₀ + 1) fun k hk => by rw [h k (by omega), trace_pow_eq_sum_nonzeroSpectrum B (by omega)]

theorem productMultiset_ne_zero_of_mem {m : ℕ} {c : ℂ} {t : Fin m → ℂ} (hc : c ≠ 0)
    (ht : ∀ i, t i ≠ 0) {x : ℂ} (hx : x ∈ productMultiset c t) : x ≠ 0 := by
  obtain ⟨S, _, rfl⟩ := Multiset.mem_map.mp hx
  exact mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun i _ => ht i)

/-- **The product form, read on the nonzero eigenvalues.** If `B` has a spectrum of product form
(Lemma 46.7), then `B` has no nonzero eigenvalue, or its nonzero eigenvalues with
multiplicities are `{c ∏_{i ∈ S} t_i : S ⊆ {1, …, m}}` with `m ≤ l` and nonzero `c, t_i`. -/
theorem nonzeroSpectrum_of_productFormSpectrum {ι : Type} [Fintype ι] [DecidableEq ι] {l : ℕ}
    {B : Matrix ι ι ℂ} (hB : ProductFormSpectrum l B) :
    nonzeroSpectrum B = 0 ∨ ∃ m ≤ l, ∃ c : ℂ, c ≠ 0 ∧ ∃ t : Fin m → ℂ, (∀ i, t i ≠ 0) ∧
      nonzeroSpectrum B = productMultiset c t := by
  rcases hB with ⟨k, hk⟩ | ⟨m, hm, c, hc, t, ht, k, hk⟩
  · left
    rw [nonzeroSpectrum, hk, roots_X_pow, Multiset.filter_eq_nil]
    intro x hx
    rw [Multiset.mem_nsmul] at hx
    simpa using (Multiset.mem_singleton.mp hx.2)
  · right
    refine ⟨m, hm, c, hc, t, ht, ?_⟩
    have hprod : (∏ S : Finset (Fin m), (X - C (c * ∏ i ∈ S, t i)) : ℂ[X]) =
        ((productMultiset c t).map fun a => X - C a).prod := by
      rw [productMultiset, Multiset.map_map, Finset.prod_eq_multiset_prod]
      rfl
    have hne : (X ^ k * ∏ S : Finset (Fin m), (X - C (c * ∏ i ∈ S, t i)) : ℂ[X]) ≠ 0 :=
      hk ▸ (charpoly_monic B).ne_zero
    rw [nonzeroSpectrum, hk, roots_mul hne, roots_X_pow, hprod, roots_multiset_prod_X_sub_C,
      Multiset.filter_add, Multiset.filter_eq_self.mpr
        (fun x hx => productMultiset_ne_zero_of_mem hc ht hx),
      Multiset.filter_eq_nil.mpr, zero_add]
    intro x hx
    rw [Multiset.mem_nsmul] at hx
    simpa using (Multiset.mem_singleton.mp hx.2)

/-- `S ↦ Sᶜ` as a permutation of the subsets of `Fin m`. -/
def complEquiv (m : ℕ) : Finset (Fin m) ≃ Finset (Fin m) :=
  ⟨compl, compl, compl_compl, compl_compl⟩

/-- **The product form has `2^m` members and is invariant under `λ ↦ κ/λ`**, with
`κ = c² t_1 ⋯ t_m`: the member of `S` goes to the member of the complement of `S`. -/
theorem powerOfTwoReciprocal_productMultiset {m : ℕ} {c : ℂ} {t : Fin m → ℂ} (hc : c ≠ 0)
    (ht : ∀ i, t i ≠ 0) : PowerOfTwoReciprocal (productMultiset c t) := by
  classical
  refine ⟨⟨m, ?_⟩, c ^ 2 * ∏ i, t i, mul_ne_zero (pow_ne_zero _ hc)
    (Finset.prod_ne_zero_iff.mpr fun i _ => ht i), ?_⟩
  · rw [productMultiset, Multiset.card_map, Finset.card_val, Finset.card_univ,
      Fintype.card_finset, Fintype.card_fin]
  · have hstep : ∀ S : Finset (Fin m),
        c ^ 2 * (∏ i, t i) / (c * ∏ i ∈ S, t i) = c * ∏ i ∈ (complEquiv m) S, t i := by
      intro S
      have hS : (∏ i ∈ S, t i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => ht i
      rw [← Finset.prod_mul_prod_compl S t]
      change c ^ 2 * ((∏ i ∈ S, t i) * ∏ i ∈ Sᶜ, t i) / (c * ∏ i ∈ S, t i) = c * ∏ i ∈ Sᶜ, t i
      field_simp
    rw [productMultiset, Multiset.map_map]
    have : ((fun x => (c ^ 2 * ∏ i, t i) / x) ∘ fun S : Finset (Fin m) => c * ∏ i ∈ S, t i) =
        (fun S : Finset (Fin m) => c * ∏ i ∈ S, t i) ∘ (complEquiv m) := by
      funext S
      simp only [Function.comp_apply]
      exact hstep S
    rw [this, ← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- **Corollary 46.8, the first step.** If `tr (M^k) = tr (B^k)` for all `k ≥ k₀`, and
`B` has a spectrum of product form, then `M` has no nonzero eigenvalue, or the number of its nonzero
eigenvalues (with multiplicities) is a power of two and their multiset is invariant under
`λ ↦ κ/λ` for some `κ ≠ 0`. -/
theorem nonzeroSpectrum_of_trace_pow_eq_productForm {p ι : Type} [Fintype p] [DecidableEq p]
    [Fintype ι] [DecidableEq ι] {l : ℕ} (M : Matrix p p ℂ) (B : Matrix ι ι ℂ)
    (hB : ProductFormSpectrum l B) (k₀ : ℕ)
    (h : ∀ k, k₀ ≤ k → (M ^ k).trace = (B ^ k).trace) :
    nonzeroSpectrum M = 0 ∨ PowerOfTwoReciprocal (nonzeroSpectrum M) := by
  rw [nonzeroSpectrum_eq_of_trace_pow_eq M B k₀ h]
  rcases nonzeroSpectrum_of_productFormSpectrum hB with h0 | ⟨m, _, c, hc, t, ht, he⟩
  · exact Or.inl h0
  · rw [he]
    exact Or.inr (powerOfTwoReciprocal_productMultiset hc ht)

end SymPlGH.Paper.MatchgateCycles
