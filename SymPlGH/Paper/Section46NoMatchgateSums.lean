module

public import SymPlGH.Paper.Section46MatchgateCyclesCorollary
public import SymPlGH.Paper.Section46MatchgateJoining

/-!
# Corollary 46.10: no sum of matchgate contractions

Corollary 46.10 (`coro:46.no-matchgate-sums`), first on explicit matrices. For `g` in a finite
index set let `B_g` be a product of the kind of Lemma 46.7 (the matrix of a site) and `X_g` a
square matrix with `tr X_g = tr B_g^8` (the matrix of the cut), and let `D = d M` with `M = C₈`,
`d = 8`, or `M = bip(H₁₂^±)`, `d = 24`.

* `nonzeroSpectrum_smul`: the nonzero eigenvalues of `c A` are `c` times those of `A`.
* `nonzeroSpectrum_sum_eq_of_sum_trace_pow_eq`: if `Σ_g tr (B_g^n) = tr (B^n)` for all large `n`,
  the nonzero spectra of the `B_g` add up to that of `B`.
* `coro_no_matchgate_sums_c8_of`, `coro_no_matchgate_sums_paley_of`: the two parts, for matrices
  `B_g` whose spectra have the product form of Lemma 46.7.
* `coro_no_matchgate_sums_matrices`: parts (i) and (ii) together, for products of factors of
  Lemma 46.7: the equations `Σ_g tr (B_g^n) = tr ((8 C₈)^n)` for all large `n` and
  `Σ_g tr (X_g^p) = (8^13)^p` for all large `p` do not both hold, and neither do the equations
  `Σ_g tr (B_g^n) = tr ((24 bip(H₁₂^±))^n)` and `Σ_g tr (X_g^p) = 2 (12 · 24^8 · 48^4)^p`.
* The explicit matrices, from functions `Θ`, `Φ₁₀`, `Φ₈` of `2l`, `10l`, `8l` bits: `siteOpen`
  (`Ω`), `siteValueMatrix` (`Γ`, the site `siteValue`), `edgeMatrix` (`Θ(ϱη, ϱξ)`),
  `siteMatrix` (the matrix `B` of a site) and `cutMatrix` (the matrix `X` of the cut);
  `trace_cutMatrix` is (46.common-graph), `Tr X = Tr B^8`, and `siteMatrix_eq_prod` writes `B` as
  `A_Γ A_Θ` or `A_Γ Rev A_Θ Rev`.
* `coro_no_matchgate_sums`: **Corollary 46.10** as printed, with Lemma 46.9
  (`lemma_matchgate_joining`) for the site.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.MatchgateCycles

open Matrix SymPlGH.Bridge
open SymPlGH.Paper.TensorPowerRank (paleyTwinnedDouble)

/-! ## Spectra of scalar multiples and of sums -/

section Spectra

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The nonzero eigenvalues of `c A`, `c ≠ 0`, are `c` times those of `A`. -/
theorem nonzeroSpectrum_smul (A : Matrix n n ℂ) {c : ℂ} (hc : c ≠ 0) :
    nonzeroSpectrum (c • A) = (nonzeroSpectrum A).map (c * ·) := by
  refine nonzeroSpectrum_eq_of_trace_pow_eq_sum (c • A) _ ?_ 1 fun k hk => ?_
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    exact mul_ne_zero hc (mem_nonzeroSpectrum_ne_zero A hy)
  · rw [smul_pow, Matrix.trace_smul, trace_pow_eq_sum_nonzeroSpectrum A (by omega), smul_eq_mul,
      ← Multiset.sum_map_mul_left, Multiset.map_map]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun x _ => by simp [mul_pow])

/-- The property of Corollary 46.8 passes from `c s` to `s`, `c ≠ 0`. -/
theorem powerOfTwoReciprocal_of_map_mul {s : Multiset ℂ} {c : ℂ} (hc : c ≠ 0)
    (h : PowerOfTwoReciprocal (s.map (c * ·))) : PowerOfTwoReciprocal s := by
  obtain ⟨⟨m, hm⟩, κ, hκ0, hκ⟩ := h
  refine ⟨⟨m, by rwa [Multiset.card_map] at hm⟩, κ / c ^ 2, div_ne_zero hκ0 (pow_ne_zero 2 hc), ?_⟩
  have e := congrArg (Multiset.map (c⁻¹ * ·)) hκ
  simp only [Multiset.map_map] at e
  calc s.map (fun x => κ / c ^ 2 / x) = s.map ((c⁻¹ * ·) ∘ (fun x => κ / x) ∘ (c * ·)) :=
        Multiset.map_congr rfl fun x _ => by
          simp only [Function.comp_apply]
          field_simp
    _ = s.map ((c⁻¹ * ·) ∘ (c * ·)) := e
    _ = s := by
        conv_rhs => rw [← Multiset.map_id s]
        exact Multiset.map_congr rfl fun x _ => by simp [hc]

theorem sum_map_pow_finsetSum {ι : Type} [Fintype ι] (s : ι → Multiset ℂ) (k : ℕ) :
    ((∑ g, s g).map (· ^ k)).sum = ∑ g, ((s g).map (· ^ k)).sum :=
  map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (· ^ k))) s Finset.univ

theorem mem_finsetSum_ne_zero {ι : Type} [Fintype ι] {κ : ι → Type} [∀ g, Fintype (κ g)]
    [∀ g, DecidableEq (κ g)] (A : ∀ g, Matrix (κ g) (κ g) ℂ) {x : ℂ}
    (hx : x ∈ ∑ g, nonzeroSpectrum (A g)) : x ≠ 0 := by
  obtain ⟨g, _, hg⟩ := Multiset.mem_sum.mp hx
  exact mem_nonzeroSpectrum_ne_zero _ hg

/-- If `Σ_g tr (B_g^n) = Σ_{x ∈ D} x^n` for all large `n`, with `D` a multiset of nonzero numbers,
the nonzero spectra of the `B_g`, with multiplicities, add up to `D`. -/
theorem nonzeroSpectrum_sum_eq_of_sum_trace_pow_eq_sum {ι : Type} [Fintype ι] {κ : ι → Type}
    [∀ g, Fintype (κ g)] [∀ g, DecidableEq (κ g)] (A : ∀ g, Matrix (κ g) (κ g) ℂ)
    (D : Multiset ℂ) (hD : ∀ x ∈ D, x ≠ 0) (k₀ : ℕ)
    (h : ∀ k, k₀ ≤ k → ∑ g, (A g ^ k).trace = (D.map (· ^ k)).sum) :
    ∑ g, nonzeroSpectrum (A g) = D :=
  multiset_eq_of_powerSum_eq (fun _ hx => mem_finsetSum_ne_zero A hx) hD (k₀ + 1) fun k hk => by
    rw [sum_map_pow_finsetSum, ← h k (by omega)]
    exact Finset.sum_congr rfl fun g _ => (trace_pow_eq_sum_nonzeroSpectrum _ (by omega)).symm

/-- If `Σ_g tr (B_g^n) = tr (B^n)` for all large `n`, the nonzero spectra of the `B_g` add up to
that of `B`. -/
theorem nonzeroSpectrum_sum_eq_of_sum_trace_pow_eq {ι : Type} [Fintype ι] {κ : ι → Type}
    [∀ g, Fintype (κ g)] [∀ g, DecidableEq (κ g)] (A : ∀ g, Matrix (κ g) (κ g) ℂ)
    (B : Matrix n n ℂ) (k₀ : ℕ) (h : ∀ k, k₀ ≤ k → ∑ g, (A g ^ k).trace = (B ^ k).trace) :
    ∑ g, nonzeroSpectrum (A g) = nonzeroSpectrum B :=
  nonzeroSpectrum_sum_eq_of_sum_trace_pow_eq_sum A _
    (fun _ hx => mem_nonzeroSpectrum_ne_zero B hx) (k₀ + 1) fun k hk => by
      rw [h k (by omega), trace_pow_eq_sum_nonzeroSpectrum B (by omega)]

/-- If all members of the nonzero spectrum of `A` have `k`-th power `a`, then
`tr (A^k) = r a` with `r` the number of nonzero eigenvalues. -/
theorem trace_pow_eq_card_mul {A : Matrix n n ℂ} {k : ℕ} (hk : k ≠ 0) {a : ℂ}
    (h : ∀ x ∈ nonzeroSpectrum A, x ^ k = a) :
    (A ^ k).trace = Multiset.card (nonzeroSpectrum A) * a := by
  rw [trace_pow_eq_sum_nonzeroSpectrum A hk, Multiset.map_congr rfl h]
  simp

end Spectra

/-! ## The two matrices `D = d M` -/

/-- Every nonzero eigenvalue of `8 C₈` has eighth power `8^12`, and there are eight of them. -/
theorem c8_smul_facts :
    (∀ x ∈ nonzeroSpectrum ((8 : ℂ) • c8Complex), x ^ 8 = 8 ^ 12) ∧
      Multiset.card (nonzeroSpectrum ((8 : ℂ) • c8Complex)) = 8 := by
  have hD : ((8 : ℂ) • c8Complex) ^ 8 = (8 ^ 12 : ℂ) • ((8 : ℂ) • c8Complex) ^ 0 := by
    rw [smul_pow, c8Complex_pow_eight, smul_smul, pow_zero, pow_zero]
    norm_num
  have h8 : ∀ x ∈ nonzeroSpectrum ((8 : ℂ) • c8Complex), x ^ 8 = 8 ^ 12 := fun x hx => by
    simpa using pow_eq_of_mem_nonzeroSpectrum hx hD
  refine ⟨h8, ?_⟩
  have e := trace_pow_eq_card_mul (by norm_num) h8
  rw [hD, pow_zero, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at e
  have : (Multiset.card (nonzeroSpectrum ((8 : ℂ) • c8Complex)) : ℂ) = 8 := by
    have h12 : (8 : ℂ) ^ 12 ≠ 0 := by norm_num
    apply mul_right_cancel₀ h12
    rw [← e]
    norm_num
  exact_mod_cast this

/-- Every nonzero eigenvalue of `24 bip(H₁₂^±)` has eighth power `24^8 · 48^4`, and there are
twenty-four of them. -/
theorem paley_smul_facts :
    (∀ x ∈ nonzeroSpectrum ((24 : ℂ) • paleyTwinnedDouble), x ^ 8 = 24 ^ 8 * 48 ^ 4) ∧
      Multiset.card (nonzeroSpectrum ((24 : ℂ) • paleyTwinnedDouble)) = 24 := by
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨_, h2, _⟩ := paleyTwinnedDouble_facts
    have hP : paleyTwinnedDouble ^ 10 = (48 ^ 4 : ℂ) • paleyTwinnedDouble ^ 2 := by
      have h2' : (paleyTwinnedDouble ^ 2) ^ 2 = (48 : ℂ) • paleyTwinnedDouble ^ 2 := by
        rw [sq paleyTwinnedDouble, h2, pow_one]
        norm_num
      calc paleyTwinnedDouble ^ 10 = ((paleyTwinnedDouble ^ 2) ^ 2) ^ 2 * paleyTwinnedDouble ^ 2 :=
            by rw [← pow_mul, ← pow_mul, ← pow_add]
        _ = _ := by
            rw [h2', smul_pow, h2', smul_smul, smul_mul_assoc, ← sq, h2', smul_smul]
            norm_num
    have hD : ((24 : ℂ) • paleyTwinnedDouble) ^ 10 =
        (24 ^ 8 * 48 ^ 4 : ℂ) • ((24 : ℂ) • paleyTwinnedDouble) ^ 2 := by
      rw [smul_pow, smul_pow, hP, smul_smul, smul_smul]
      norm_num
    have h := pow_eq_of_mem_nonzeroSpectrum hx hD
    have hx0 := mem_nonzeroSpectrum_ne_zero _ hx
    have : x ^ 2 * (x ^ 8 - 24 ^ 8 * 48 ^ 4) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hx0))
  · rw [nonzeroSpectrum_smul _ (by norm_num), Multiset.card_map,
      card_nonzeroSpectrum_paleyTwinnedDouble]

/-! ## The corollary for spectra of product form -/

section Sums

variable {h : ℕ} (l : Fin h → ℕ) (A : ∀ g, Matrix (Finset (Fin (l g))) (Finset (Fin (l g))) ℂ)
  {κ : Fin h → Type} [∀ g, Fintype (κ g)] [∀ g, DecidableEq (κ g)] (K : ∀ g, Matrix (κ g) (κ g) ℂ)

omit [∀ g, DecidableEq (κ g)] in
/-- The common part of the two cases: the nonzero spectra of the `B_g` add up to that of `D`,
and `tr X_g = r_g a` with `r_g` the number of the nonzero eigenvalues of `B_g`. -/
theorem shares_of_sum_trace_pow_eq {n : Type} [Fintype n] [DecidableEq n] (D : Matrix n n ℂ)
    {a : ℂ} (ha : ∀ x ∈ nonzeroSpectrum D, x ^ 8 = a)
    (hK : ∀ g, (K g).trace = (A g ^ 8).trace) (n₀ : ℕ)
    (hn : ∀ n, n₀ ≤ n → ∑ g, (A g ^ n).trace = (D ^ n).trace) :
    ∑ g, nonzeroSpectrum (A g) = nonzeroSpectrum D ∧
      ∀ g, (K g).trace = Multiset.card (nonzeroSpectrum (A g)) * a := by
  have hs := nonzeroSpectrum_sum_eq_of_sum_trace_pow_eq A D n₀ hn
  refine ⟨hs, fun g => ?_⟩
  rw [hK g]
  refine trace_pow_eq_card_mul (by norm_num) fun x hx => ha x ?_
  rw [← hs]
  exact Multiset.mem_of_le (Finset.single_le_sum (f := fun g => nonzeroSpectrum (A g))
    (fun _ _ => zero_le) (Finset.mem_univ g)) hx

/-- **Corollary 46.10 (i), on spectra.** If the spectra of the `B_g` have the product form of
Lemma 46.7 and `tr X_g = tr B_g^8`, then `Σ_g tr (B_g^n) = tr ((8 C₈)^n)` for all large `n` and
`Σ_g tr (X_g^p) = (8^13)^p` for all large `p` do not both hold. -/
theorem coro_no_matchgate_sums_c8_of (hA : ∀ g, ProductFormSpectrum (l g) (A g))
    (hK : ∀ g, (K g).trace = (A g ^ 8).trace) :
    ¬ ((∃ n₀, ∀ n, n₀ ≤ n → ∑ g, (A g ^ n).trace = (((8 : ℂ) • c8Complex) ^ n).trace) ∧
      ∃ p₀, ∀ p, p₀ ≤ p → ∑ g, (K g ^ p).trace = ((8 : ℂ) ^ 13) ^ p) := by
  rintro ⟨⟨n₀, hn⟩, p₀, hp⟩
  obtain ⟨h8, hcard⟩ := c8_smul_facts
  obtain ⟨hs, hr⟩ := shares_of_sum_trace_pow_eq l A K _ h8 hK n₀ hn
  -- the cut: one nonzero eigenvalue `8^13` among all the `X_g`
  have ht : ∑ g, nonzeroSpectrum (K g) = {(8 : ℂ) ^ 13} :=
    nonzeroSpectrum_sum_eq_of_sum_trace_pow_eq_sum K _ (by simp) p₀ fun p hp' => by
      rw [hp p hp']
      simp
  obtain ⟨g₀, -, hg₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
    (f := fun g => nonzeroSpectrum (K g)) (by rw [ht]; exact Multiset.singleton_ne_zero _)
  have hle : nonzeroSpectrum (K g₀) ≤ {(8 : ℂ) ^ 13} := by
    rw [← ht]
    exact Finset.single_le_sum (f := fun g => nonzeroSpectrum (K g)) (fun _ _ => zero_le)
      (Finset.mem_univ g₀)
  have hK₀ : nonzeroSpectrum (K g₀) = {(8 : ℂ) ^ 13} :=
    (Multiset.le_singleton.mp hle).resolve_left hg₀
  have htr : (K g₀).trace = (8 : ℂ) ^ 13 := by
    have := trace_pow_eq_sum_nonzeroSpectrum (K g₀) (k := 1) one_ne_zero
    rw [pow_one, hK₀] at this
    simpa using this
  -- so `B_{g₀}` carries all eight eigenvalues
  have hr₀ : Multiset.card (nonzeroSpectrum (A g₀)) = 8 := by
    have e := hr g₀
    rw [htr] at e
    have : (Multiset.card (nonzeroSpectrum (A g₀)) : ℂ) = 8 := by
      have h12 : (8 : ℂ) ^ 12 ≠ 0 := by norm_num
      apply mul_right_cancel₀ h12
      rw [← e]
      norm_num
    exact_mod_cast this
  have hle' : nonzeroSpectrum (A g₀) ≤ nonzeroSpectrum ((8 : ℂ) • c8Complex) := by
    rw [← hs]
    exact Finset.single_le_sum (f := fun g => nonzeroSpectrum (A g)) (fun _ _ => zero_le)
      (Finset.mem_univ g₀)
  have heq : nonzeroSpectrum (A g₀) = nonzeroSpectrum ((8 : ℂ) • c8Complex) :=
    Multiset.eq_of_le_of_card_le hle' (by rw [hcard, hr₀])
  rw [nonzeroSpectrum_smul _ (by norm_num)] at heq
  apply not_property_c8Complex
  rcases nonzeroSpectrum_of_productFormSpectrum (hA g₀) with h0 | ⟨m, -, c, hc, t, ht', hpf⟩
  · rw [h0] at heq
    exact Or.inl (Multiset.map_eq_zero.mp heq.symm)
  · rw [hpf] at heq
    refine Or.inr (powerOfTwoReciprocal_of_map_mul (c := 8) (by norm_num) ?_)
    rw [← heq]
    exact powerOfTwoReciprocal_productMultiset hc ht'

/-- **Corollary 46.10 (ii), on spectra.** If the spectra of the `B_g` have the product form of
Lemma 46.7 and `tr X_g = tr B_g^8`, then `Σ_g tr (B_g^n) = tr ((24 bip(H₁₂^±))^n)` for all large
`n` and `Σ_g tr (X_g^p) = 2 (12 · 24^8 · 48^4)^p` for all large `p` do not both hold. -/
theorem coro_no_matchgate_sums_paley_of (hA : ∀ g, ProductFormSpectrum (l g) (A g))
    (hK : ∀ g, (K g).trace = (A g ^ 8).trace) :
    ¬ ((∃ n₀, ∀ n, n₀ ≤ n →
        ∑ g, (A g ^ n).trace = (((24 : ℂ) • paleyTwinnedDouble) ^ n).trace) ∧
      ∃ p₀, ∀ p, p₀ ≤ p → ∑ g, (K g ^ p).trace = 2 * ((12 : ℂ) * 24 ^ 8 * 48 ^ 4) ^ p) := by
  rintro ⟨⟨n₀, hn⟩, p₀, hp⟩
  obtain ⟨h8, hcard⟩ := paley_smul_facts
  obtain ⟨hs, hr⟩ := shares_of_sum_trace_pow_eq l A K _ h8 hK n₀ hn
  set b : ℂ := 12 * 24 ^ 8 * 48 ^ 4 with hb
  have hb0 : b ≠ 0 := by rw [hb]; norm_num
  -- the cut: the nonzero eigenvalues of all the `X_g` are `b, b`
  have ht : ∑ g, nonzeroSpectrum (K g) = Multiset.replicate 2 b :=
    nonzeroSpectrum_sum_eq_of_sum_trace_pow_eq_sum K _
      (fun x hx => by rw [Multiset.eq_of_mem_replicate hx]; exact hb0) p₀ fun p hp' => by
        rw [hp p hp']
        simp [two_mul]
  -- every `r_g` is zero
  have hr0 : ∀ g, Multiset.card (nonzeroSpectrum (A g)) = 0 := by
    intro g
    have hle : nonzeroSpectrum (K g) ≤ Multiset.replicate 2 b := by
      rw [← ht]
      exact Finset.single_le_sum (f := fun g => nonzeroSpectrum (K g)) (fun _ _ => zero_le)
        (Finset.mem_univ g)
    obtain ⟨j, hj, hKj⟩ := Multiset.le_replicate_iff.mp hle
    have htr : (K g).trace = j * b := by
      have := trace_pow_eq_sum_nonzeroSpectrum (K g) (k := 1) one_ne_zero
      rw [pow_one, hKj] at this
      simpa using this
    have e := hr g
    rw [htr, hb] at e
    have hcj : (Multiset.card (nonzeroSpectrum (A g)) : ℂ) = 12 * j := by
      have h12 : (24 : ℂ) ^ 8 * 48 ^ 4 ≠ 0 := by norm_num
      apply mul_right_cancel₀ h12
      linear_combination -e
    have hcj' : Multiset.card (nonzeroSpectrum (A g)) = 12 * j := by exact_mod_cast hcj
    rcases nonzeroSpectrum_of_productFormSpectrum (hA g) with h0 | ⟨m, -, c, hc, t, ht', hpf⟩
    · rw [h0]; rfl
    · obtain ⟨⟨m', hm'⟩, -⟩ := powerOfTwoReciprocal_productMultiset hc ht'
      rw [← hpf, hcj'] at hm'
      interval_cases j
      · simpa using hcj'
      · exact absurd hm'.symm (not_powerOfTwo_twelve m')
      · exact absurd hm'.symm (not_powerOfTwo_twentyFour m')
  have := congrArg Multiset.card hs
  rw [hcard, ← Multiset.cardHom_apply, map_sum Multiset.cardHom] at this
  simp [hr0] at this

/-- **Corollary 46.10, on explicit matrices.** Let `h ≥ 1`, and for `g = 1, …, h` let
`l_g ≥ 1`, let `B_g` be a product of finitely many factors `A_Γ`, `Rev A_Γ Rev` and transposes of
these, `Γ` a function of `2 l_g` bits satisfying (27.mgi) (the matrices of Lemma 46.7), and let
`X_g` be a square matrix with `tr X_g = tr B_g^8`.
(i) The equations `Σ_g tr (B_g^n) = tr ((8 C₈)^n)` for all large `n` and
`Σ_g tr (X_g^p) = (8^13)^p` for all large `p` do not both hold.
(ii) The equations `Σ_g tr (B_g^n) = tr ((24 bip(H₁₂^±))^n)` for all large `n` and
`Σ_g tr (X_g^p) = 2 (12 · 24^8 · 48^4)^p` for all large `p` do not both hold. -/
theorem coro_no_matchgate_sums_matrices (hl : ∀ g, 1 ≤ l g)
    (hA : ∀ g, ∃ L : List (Matrix (Finset (Fin (l g))) (Finset (Fin (l g))) ℂ),
      (∀ M ∈ L, IsMatchgateFactor (l g) M) ∧ A g = L.prod)
    (hK : ∀ g, (K g).trace = (A g ^ 8).trace) :
    ¬ ((∃ n₀, ∀ n, n₀ ≤ n → ∑ g, (A g ^ n).trace = (((8 : ℂ) • c8Complex) ^ n).trace) ∧
        ∃ p₀, ∀ p, p₀ ≤ p → ∑ g, (K g ^ p).trace = ((8 : ℂ) ^ 13) ^ p) ∧
      ¬ ((∃ n₀, ∀ n, n₀ ≤ n →
          ∑ g, (A g ^ n).trace = (((24 : ℂ) • paleyTwinnedDouble) ^ n).trace) ∧
        ∃ p₀, ∀ p, p₀ ≤ p → ∑ g, (K g ^ p).trace = 2 * ((12 : ℂ) * 24 ^ 8 * 48 ^ 4) ^ p) := by
  have hA' : ∀ g, ProductFormSpectrum (l g) (A g) := fun g => by
    obtain ⟨L, hL, e⟩ := hA g
    rw [e]
    exact lemma_46_7 (hl g) L hL
  exact ⟨coro_no_matchgate_sums_c8_of l A K hA' hK, coro_no_matchgate_sums_paley_of l A K hA' hK⟩

end Sums

/-! ## The matrices of a site and of the cut -/

section Site

variable (l : ℕ) (direct : Bool) (Θ : Finset (Fin (2 * l)) → ℂ) (Φ₁₀ : Finset (Fin (10 * l)) → ℂ)
  (Φ₈ : Finset (Fin (8 * l)) → ℂ)

/-- `Ω(ξ, η; ϑ, ω)`: a vertex of the cycle with its satellite and the eight edges between them,
the edges `e_1, …, e_4` not joined to the satellite:
`Σ_{ζ_1, …, ζ_8, ϑ_5, …, ϑ_8} Φ₁₀(ξ, ζ_1, …, ζ_8, η) ∏_i Θ(ϱζ_i, ϑ_i)
Φ₈(ϱϑ_8, ϱϑ_7, ϱϑ_6, ϱϑ_5, ω_4, ω_3, ω_2, ω_1)`, with `ϱ = rev` for the plane joining and
`ϱ = id` for the direct joining. -/
def siteOpen (ξ η : Finset (Fin l)) (b ω : Fin 4 → Finset (Fin l)) : ℂ :=
  ∑ ζ : Fin 8 → Finset (Fin l), ∑ c : Fin 4 → Finset (Fin l),
    Φ₁₀ (blockSet (8 + 2) l (vertexBlocks ξ ζ η)) *
      (∏ i : Fin 8, twoBlockValue l Θ (facing l direct (ζ i)) (Fin.append b c i)) *
      Φ₈ (blockSet 8 l (Fin.append (fun i => facing l direct (c (Fin.rev i)))
        (fun i => ω (Fin.rev i))))

/-- The matrix `Γ`, with the entry `Γ(ξ, η)` (the site, `siteValue`) at `(ξ, η)`. -/
def siteValueMatrix : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ :=
  Matrix.of (siteValue l 8 direct Θ Φ₁₀ Φ₈)

/-- The matrix with the entry `Θ(ϱη, ϱξ)` at `(η, ξ)`. -/
def edgeMatrix : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ :=
  Matrix.of fun η ξ => twoBlockValue l Θ (facing l direct η) (facing l direct ξ)

/-- **The matrix of a site** `B`: `B(ξ, ξ') = Σ_η Γ(ξ, η) Θ(ϱη, ϱξ')`. -/
def siteMatrix : Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ :=
  siteValueMatrix l direct Θ Φ₁₀ Φ₈ * edgeMatrix l direct Θ

/-- **The matrix of the cut** `X`, indexed by quadruples of strings:
`X(ϑ', ϑ) = Σ_{ξ, η, ξ'} Ω(ξ, η; ϑ, ϱϑ') Θ(ϱη, ϱξ') B^7(ξ', ξ)`. -/
def cutMatrix : Matrix (Fin 4 → Finset (Fin l)) (Fin 4 → Finset (Fin l)) ℂ :=
  Matrix.of fun ϑ' ϑ => ∑ ξ, ∑ η, ∑ ξ',
    siteOpen l direct Θ Φ₁₀ Φ₈ ξ η ϑ (fun i => facing l direct (ϑ' i)) *
      twoBlockValue l Θ (facing l direct η) (facing l direct ξ') *
      (siteMatrix l direct Θ Φ₁₀ Φ₈ ^ 7) ξ' ξ

theorem facing_append_rev (b c : Fin 4 → Finset (Fin l)) :
    (fun i : Fin 8 => facing l direct (Fin.append b c (Fin.rev i))) =
      Fin.append (fun i => facing l direct (c (Fin.rev i))) (fun i => facing l direct (b (Fin.rev i))) := by
  funext i
  fin_cases i <;> rfl

/-- `Σ_ϑ Ω(ξ, η; ϑ, ϱϑ) = Γ(ξ, η)`. -/
theorem sum_siteOpen (ξ η : Finset (Fin l)) :
    ∑ b : Fin 4 → Finset (Fin l), siteOpen l direct Θ Φ₁₀ Φ₈ ξ η b (fun i => facing l direct (b i)) =
      siteValue l 8 direct Θ Φ₁₀ Φ₈ ξ η := by
  rw [siteValue]
  simp only [siteOpen]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  rw [← Fintype.sum_prod_type', ← (Fin.appendEquiv 4 4).sum_comp]
  refine Fintype.sum_congr _ _ fun bc => ?_
  simp only [Fin.appendEquiv_apply]
  rw [← facing_append_rev]

/-- (46.common-graph): `Tr X = Tr B^8`. -/
theorem trace_cutMatrix :
    (cutMatrix l direct Θ Φ₁₀ Φ₈).trace = (siteMatrix l direct Θ Φ₁₀ Φ₈ ^ 8).trace := by
  have e : (cutMatrix l direct Θ Φ₁₀ Φ₈).trace =
      (siteValueMatrix l direct Θ Φ₁₀ Φ₈ * (edgeMatrix l direct Θ *
        siteMatrix l direct Θ Φ₁₀ Φ₈ ^ 7)).trace := by
    simp only [Matrix.trace, Matrix.diag, cutMatrix, Matrix.of_apply, Matrix.mul_apply,
      siteValueMatrix]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [← sum_siteOpen, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ϑ _ => ?_
    simp only [edgeMatrix, Matrix.of_apply, Finset.mul_sum, mul_assoc]
  rw [e, ← Matrix.mul_assoc, ← siteMatrix, ← pow_succ']

theorem blockPart_joinSet_zero (α β : Finset (Fin l)) :
    blockPart (N := 2) (joinSet l α β) 0 = α := by
  ext j
  have : (finProdFinEquiv ((0 : Fin 2), j) : Fin (2 * l)) = rowPlace l j :=
    Fin.ext (by simp [finProdFinEquiv, rowPlace])
  simp [blockPart, this, rowPlace_mem_joinSet]

theorem blockPart_joinSet_one (α β : Finset (Fin l)) :
    blockPart (N := 2) (joinSet l α β) 1 = revSet l β := by
  ext j
  have : (finProdFinEquiv ((1 : Fin 2), j) : Fin (2 * l)) = colPlace l (Fin.rev j) :=
    Fin.ext (by simp [finProdFinEquiv, colPlace, Fin.val_rev]; omega)
  simp [blockPart, this, colPlace_mem_joinSet, mem_revSet]

theorem siteValueMatrix_eq :
    siteValueMatrix l direct Θ Φ₁₀ Φ₈ =
      gammaMatrix l (siteFunction l 8 direct Θ Φ₁₀ Φ₈) * revOp l := by
  ext ξ η
  rw [mul_revOp_apply, gammaMatrix_apply, siteFunction, blockPart_joinSet_zero,
    blockPart_joinSet_one, revSet_revSet]
  rfl

theorem edgeMatrix_eq :
    edgeMatrix l direct Θ =
      if direct then gammaMatrix l Θ * revOp l else revOp l * gammaMatrix l Θ := by
  ext η ξ
  cases direct
  · simp only [edgeMatrix, facing, Matrix.of_apply, Bool.false_eq_true, ite_false,
      revOp_mul_apply, gammaMatrix_apply_blockValue]
  · simp only [edgeMatrix, facing, Matrix.of_apply, ite_true, mul_revOp_apply,
      gammaMatrix_apply_blockValue, revSet_revSet]

variable {l Θ Φ₁₀ Φ₈} in
/-- The matrix `B` of a site is a product of the kind of Lemma 46.7: `A_Γ A_Θ` (plane joining) or
`A_Γ Rev A_Θ Rev` (direct joining), `Γ` the site as a function of `2l` bits. -/
theorem siteMatrix_eq_prod (hΘ : CaiFuMatchgateIdentities Θ)
    (hΓ : CaiFuMatchgateIdentities (siteFunction l 8 direct Θ Φ₁₀ Φ₈)) :
    ∃ L : List (Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ),
      (∀ M ∈ L, IsMatchgateFactor l M) ∧ siteMatrix l direct Θ Φ₁₀ Φ₈ = L.prod := by
  have fΓ : IsMatchgateFactor l (gammaMatrix l (siteFunction l 8 direct Θ Φ₁₀ Φ₈)) :=
    ⟨_, hΓ, Or.inl rfl⟩
  cases direct
  · refine ⟨[gammaMatrix l (siteFunction l 8 false Θ Φ₁₀ Φ₈), gammaMatrix l Θ], ?_, ?_⟩
    · intro M hM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
      rcases hM with rfl | rfl
      · exact fΓ
      · exact ⟨Θ, hΘ, Or.inl rfl⟩
    · rw [siteMatrix, siteValueMatrix_eq, edgeMatrix_eq]
      simp only [Bool.false_eq_true, ite_false, List.prod_cons, List.prod_nil, Matrix.mul_one]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (revOp l), revOp_mul_revOp, Matrix.one_mul]
  · refine ⟨[gammaMatrix l (siteFunction l 8 true Θ Φ₁₀ Φ₈), revOp l * gammaMatrix l Θ * revOp l],
      ?_, ?_⟩
    · intro M hM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
      rcases hM with rfl | rfl
      · exact fΓ
      · exact ⟨Θ, hΘ, Or.inr (Or.inl rfl)⟩
    · rw [siteMatrix, siteValueMatrix_eq, edgeMatrix_eq]
      simp only [ite_true, List.prod_cons, List.prod_nil, Matrix.mul_one, Matrix.mul_assoc]

end Site

/-! ## Corollary 46.10 -/

/-- **Corollary 46.10** (no sum of matchgate contractions for `C₈` and for `bip(H₁₂^±)`). Let one
of the two joinings be fixed (`direct`), and for `g = 1, …, h` let `l_g ≥ 1` and let `Θ_g`,
`Φ_{10,g}` and `Φ_{8,g}` be functions of `2 l_g`, of `10 l_g` and of `8 l_g` bits that satisfy the
matchgate identities (27.mgi), with the matrix `B_g` of a site (`siteMatrix`) and the matrix `X_g`
of the cut (`cutMatrix`).
(i) There are arbitrarily large `n` with `Σ_g Tr (B_g^n) ≠ Tr ((8 C₈)^n)`, or arbitrarily large
`p` with `Σ_g Tr (X_g^p) ≠ (8^13)^p`.
(ii) There are arbitrarily large `n` with `Σ_g Tr (B_g^n) ≠ Tr ((24 bip(H₁₂^±))^n)`, or
arbitrarily large `p` with `Σ_g Tr (X_g^p) ≠ 2 (12 · 24^8 · 48^4)^p`. -/
theorem coro_no_matchgate_sums (direct : Bool) {h : ℕ} (l : Fin h → ℕ) (hl : ∀ g, 1 ≤ l g)
    (Θ : ∀ g, Finset (Fin (2 * l g)) → ℂ) (Φ₁₀ : ∀ g, Finset (Fin (10 * l g)) → ℂ)
    (Φ₈ : ∀ g, Finset (Fin (8 * l g)) → ℂ) (hΘ : ∀ g, CaiFuMatchgateIdentities (Θ g))
    (hΦ₁₀ : ∀ g, CaiFuMatchgateIdentities (Φ₁₀ g)) (hΦ₈ : ∀ g, CaiFuMatchgateIdentities (Φ₈ g)) :
    ((∀ N : ℕ, ∃ n, N ≤ n ∧ ∑ g, (siteMatrix (l g) direct (Θ g) (Φ₁₀ g) (Φ₈ g) ^ n).trace ≠
          (((8 : ℂ) • c8Complex) ^ n).trace) ∨
        ∀ N : ℕ, ∃ p, N ≤ p ∧ ∑ g, (cutMatrix (l g) direct (Θ g) (Φ₁₀ g) (Φ₈ g) ^ p).trace ≠
          ((8 : ℂ) ^ 13) ^ p) ∧
      ((∀ N : ℕ, ∃ n, N ≤ n ∧ ∑ g, (siteMatrix (l g) direct (Θ g) (Φ₁₀ g) (Φ₈ g) ^ n).trace ≠
          (((24 : ℂ) • paleyTwinnedDouble) ^ n).trace) ∨
        ∀ N : ℕ, ∃ p, N ≤ p ∧ ∑ g, (cutMatrix (l g) direct (Θ g) (Φ₁₀ g) (Φ₈ g) ^ p).trace ≠
          2 * ((12 : ℂ) * 24 ^ 8 * 48 ^ 4) ^ p) := by
  obtain ⟨h1, h2⟩ := coro_no_matchgate_sums_matrices l
    (fun g => siteMatrix (l g) direct (Θ g) (Φ₁₀ g) (Φ₈ g))
    (fun g => cutMatrix (l g) direct (Θ g) (Φ₁₀ g) (Φ₈ g)) hl
    (fun g => siteMatrix_eq_prod direct (hΘ g)
      (lemma_matchgate_joining.2.2 (l g) direct (Θ g) (Φ₁₀ g) (Φ₈ g) (hΘ g) (hΦ₁₀ g) (hΦ₈ g)))
    (fun g => trace_cutMatrix (l g) direct (Θ g) (Φ₁₀ g) (Φ₈ g))
  constructor
  · by_contra hc
    push Not at hc
    obtain ⟨⟨N, hN⟩, P, hP⟩ := hc
    exact h1 ⟨⟨N, hN⟩, P, hP⟩
  · by_contra hc
    push Not at hc
    obtain ⟨⟨N, hN⟩, P, hP⟩ := hc
    exact h2 ⟨⟨N, hN⟩, P, hP⟩

end SymPlGH.Paper.MatchgateCycles


