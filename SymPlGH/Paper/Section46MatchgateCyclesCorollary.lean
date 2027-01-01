module

public import SymPlGH.Paper.Section46MatchgateCyclesCorollaryMatrices
public import SymPlGH.Paper.Section46MatchgateCyclesCorollaryCycles
public import SymPlGH.Paper.Section46MatchgateCyclesStep56Dense

/-!
# Corollary 46.8

Corollary 46.8 (`coro:46.no-matchgates`), on the spectra. Let `B` be a matrix whose
spectrum has the product form of Lemma 46.7 (`ProductFormSpectrum l B`); by the
lemma, `B = A_V A_E` and `B = A_V Rev A_E Rev` are such matrices for matchgate signatures `E`, `V`
on `2l` bits, and the contraction of `k` copies of `V` and `k` copies of `E` around the cycle of
length `k` is `tr (B^k)`.

* `property_of_trace_pow_eq`: if `tr (M^k) = tr (B^k)` for all large `k`, then the number of
  nonzero eigenvalues of `M` is zero, or it is a power of two and their multiset is invariant under
  `λ ↦ κ/λ` for some `κ ≠ 0`.
* `not_trace_pow_eq_c8`: this fails for `C₈`.
* `not_trace_pow_eq_paleyTwinnedDouble`: it fails for `bip(H̃₁₂)`; also with the even cycles alone
  (`not_trace_pow_eq_paleyTwinnedDouble_even`, `tr (M^{2k}) = tr (B^k)`), and in the sided reading
  (`not_trace_pow_eq_paleyTwinned_sided`, `tr ((H̃₁₂ H̃₁₂ᵀ)^k) = tr (B^k)`).
* `CorollaryProperty`: the property of Corollary 46.8 (i) as printed: the number of nonzero
  eigenvalues is zero or a power of two, and their multiset is invariant under `λ ↦ κ/λ` for some
  `κ ≠ 0`.
* Corollary 46.8 (i), (ii), (iii) for the contractions `Z_k`, `Z'_k` of matchgate signatures
  `Φ`, `Θ`, `Φ'` on `2l` bits, either joining, from the spectral form of the members of `𝒢`
  (Lemma 46.7): `coro_46_no_matchgates_criterion_of`, `coro_46_no_matchgates_c8_of`,
  `coro_46_no_matchgates_paleyTwinnedDouble_of`, `coro_46_no_matchgates_sided_of`.
* With Lemma 46.7 (`productFormSpectrum_of_mem_matchgateClass`): `coro_46_no_matchgates_criterion`,
  `coro_46_no_matchgates_c8`, `coro_46_no_matchgates_paleyTwinnedDouble`,
  `coro_46_no_matchgates_sided`, and **Corollary 46.8** as printed, (i), (ii) and (iii) together:
  `corollary_46_8`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.MatchgateCycles

open Matrix SymPlGH.Bridge
open SymPlGH.Paper.TensorPowerRank (paleyTwinnedDouble)

/-- **Corollary 46.8, the property.** If `tr (M^k) = tr (B^k)` for all `k ≥ k₀`, and
the spectrum of `B` has the product form of Lemma 46.7, then `M` has no nonzero
eigenvalue, or the number of its nonzero eigenvalues is a power of two and their multiset is
invariant under `λ ↦ κ/λ` for some `κ ≠ 0`. -/
theorem property_of_trace_pow_eq {p ι : Type} [Fintype p] [DecidableEq p] [Fintype ι]
    [DecidableEq ι] {l : ℕ} (M : Matrix p p ℂ) (B : Matrix ι ι ℂ) (hB : ProductFormSpectrum l B)
    (k₀ : ℕ) (h : ∀ k, k₀ ≤ k → (M ^ k).trace = (B ^ k).trace) :
    nonzeroSpectrum M = 0 ∨ PowerOfTwoReciprocal (nonzeroSpectrum M) :=
  nonzeroSpectrum_of_trace_pow_eq_productForm M B hB k₀ h

/-- **Corollary 46.8 for `C₈`.** No matrix with a spectrum of product form has the
traces of the powers of `C₈` for all large `k`. -/
theorem not_trace_pow_eq_c8 {ι : Type} [Fintype ι] [DecidableEq ι] {l : ℕ} (B : Matrix ι ι ℂ)
    (hB : ProductFormSpectrum l B) (k₀ : ℕ) :
    ¬ ∀ k, k₀ ≤ k → (c8Complex ^ k).trace = (B ^ k).trace := fun h =>
  not_property_c8Complex (property_of_trace_pow_eq c8Complex B hB k₀ h)

/-- **Corollary 46.8 for `bip(H̃₁₂)`.** -/
theorem not_trace_pow_eq_paleyTwinnedDouble {ι : Type} [Fintype ι] [DecidableEq ι] {l : ℕ}
    (B : Matrix ι ι ℂ) (hB : ProductFormSpectrum l B) (k₀ : ℕ) :
    ¬ ∀ k, k₀ ≤ k → (paleyTwinnedDouble ^ k).trace = (B ^ k).trace := fun h =>
  not_property_paleyTwinnedDouble (property_of_trace_pow_eq paleyTwinnedDouble B hB k₀ h)

/-- **Corollary 46.8 for `bip(H̃₁₂)`, the even cycles alone**:
`tr (M^{2k}) = tr (B^k)` for all large `k` is impossible. -/
theorem not_trace_pow_eq_paleyTwinnedDouble_even {ι : Type} [Fintype ι] [DecidableEq ι] {l : ℕ}
    (B : Matrix ι ι ℂ) (hB : ProductFormSpectrum l B) (k₀ : ℕ) :
    ¬ ∀ k, k₀ ≤ k → (paleyTwinnedDouble ^ (2 * k)).trace = (B ^ k).trace := fun h =>
  not_property_paleyTwinnedDouble_sq (property_of_trace_pow_eq (paleyTwinnedDouble ^ 2) B hB k₀
    fun k hk => by rw [← pow_mul, h k hk])

/-- **Corollary 46.8 for `bip(H̃₁₂)`, the sided reading**:
`tr ((H̃₁₂ H̃₁₂ᵀ)^k) = tr (B^k)` for all large `k` is impossible. -/
theorem not_trace_pow_eq_paleyTwinned_sided {ι : Type} [Fintype ι] [DecidableEq ι] {l : ℕ}
    (B : Matrix ι ι ℂ) (hB : ProductFormSpectrum l B) (k₀ : ℕ) :
    ¬ ∀ k, k₀ ≤ k → ((paleyTwinned * paleyTwinnedᵀ) ^ k).trace = (B ^ k).trace := fun h =>
  not_property_paleyTwinned_mul_transpose
    (property_of_trace_pow_eq (paleyTwinned * paleyTwinnedᵀ) B hB k₀ h)

/-- The property of Corollary 46.8 (i): the number of the members of `s` is zero or a power of two,
and `s` is invariant under `λ ↦ κ/λ` for some `κ ≠ 0`. -/
def CorollaryProperty (s : Multiset ℂ) : Prop :=
  (Multiset.card s = 0 ∨ ∃ m : ℕ, Multiset.card s = 2 ^ m) ∧
    ∃ κ : ℂ, κ ≠ 0 ∧ s.map (fun x => κ / x) = s

theorem corollaryProperty_iff (s : Multiset ℂ) :
    CorollaryProperty s ↔ s = 0 ∨ PowerOfTwoReciprocal s := by
  constructor
  · rintro ⟨h | h, hκ⟩
    · exact Or.inl (Multiset.card_eq_zero.mp h)
    · exact Or.inr ⟨h, hκ⟩
  · rintro (rfl | ⟨h, hκ⟩)
    · exact ⟨Or.inl rfl, 1, one_ne_zero, rfl⟩
    · exact ⟨Or.inr h, hκ⟩

variable {l : ℕ}

/-- **Corollary 46.8 (i)**, from the spectral form of the members of `𝒢`: if `F` is a square
complex matrix with `Z_k = tr (F^k)` for all `k ≥ k₀`, then the number of the nonzero eigenvalues
of `F` is zero or a power of two, and there is `κ ≠ 0` such that their multiset is invariant under
`λ ↦ κ/λ`. -/
theorem coro_46_no_matchgates_criterion_of
    (hG : ∀ A ∈ matchgateClass l, ProductFormSpectrum l A) (direct : Bool)
    {Φ Θ : Finset (Fin (2 * l)) → ℂ} (hΦ : CaiFuMatchgateIdentities Φ)
    (hΘ : CaiFuMatchgateIdentities Θ) {p : Type} [Fintype p] [DecidableEq p] (F : Matrix p p ℂ)
    (k₀ : ℕ) (h : ∀ k, k₀ ≤ k → zCycle l direct Φ Θ k = (F ^ k).trace) :
    CorollaryProperty (nonzeroSpectrum F) := by
  rw [corollaryProperty_iff]
  refine property_of_trace_pow_eq F (zMatrix l direct Φ Θ)
    (hG _ (zMatrix_mem direct hΦ hΘ)) (k₀ + 1) fun k hk => ?_
  rw [← h k (by omega), zCycle_eq_trace direct Φ Θ (by omega)]

/-- **Corollary 46.8 (ii)**, from the spectral form of the members of `𝒢`: there are arbitrarily
large `k` with `Z_k ≠ tr (C₈^k)`. -/
theorem coro_46_no_matchgates_c8_of
    (hG : ∀ A ∈ matchgateClass l, ProductFormSpectrum l A) (direct : Bool)
    {Φ Θ : Finset (Fin (2 * l)) → ℂ} (hΦ : CaiFuMatchgateIdentities Φ)
    (hΘ : CaiFuMatchgateIdentities Θ) (K : ℕ) :
    ∃ k, K ≤ k ∧ zCycle l direct Φ Θ k ≠ (c8Complex ^ k).trace := by
  by_contra hne
  push Not at hne
  exact not_property_c8Complex ((corollaryProperty_iff _).mp
    (coro_46_no_matchgates_criterion_of hG direct hΦ hΘ c8Complex K hne))

/-- **Corollary 46.8 (ii)** for `bip(H₁₂^±)`, from the spectral form of the members of `𝒢`: there
are arbitrarily large `k` with `Z_k ≠ tr (bip(H₁₂^±)^k)`. -/
theorem coro_46_no_matchgates_paleyTwinnedDouble_of
    (hG : ∀ A ∈ matchgateClass l, ProductFormSpectrum l A) (direct : Bool)
    {Φ Θ : Finset (Fin (2 * l)) → ℂ} (hΦ : CaiFuMatchgateIdentities Φ)
    (hΘ : CaiFuMatchgateIdentities Θ) (K : ℕ) :
    ∃ k, K ≤ k ∧ zCycle l direct Φ Θ k ≠ (paleyTwinnedDouble ^ k).trace := by
  by_contra hne
  push Not at hne
  exact not_property_paleyTwinnedDouble ((corollaryProperty_iff _).mp
    (coro_46_no_matchgates_criterion_of hG direct hΦ hΘ paleyTwinnedDouble K hne))

/-- **Corollary 46.8 (iii)**, from the spectral form of the members of `𝒢`: there are arbitrarily
large `k` with `Z'_k ≠ tr ((H₁₂^± (H₁₂^±)ᵀ)^k)`. -/
theorem coro_46_no_matchgates_sided_of
    (hG : ∀ A ∈ matchgateClass l, ProductFormSpectrum l A) (direct : Bool)
    {Φ Θ Φ' : Finset (Fin (2 * l)) → ℂ} (hΦ : CaiFuMatchgateIdentities Φ)
    (hΘ : CaiFuMatchgateIdentities Θ) (hΦ' : CaiFuMatchgateIdentities Φ') (K : ℕ) :
    ∃ k, K ≤ k ∧ zCycleSided l direct Φ Θ Φ' k ≠ ((paleyTwinned * paleyTwinnedᵀ) ^ k).trace := by
  by_contra hne
  push Not at hne
  refine not_property_paleyTwinned_mul_transpose (property_of_trace_pow_eq _
    (zMatrixSided l direct Φ Θ Φ') (hG _ (zMatrixSided_mem direct hΦ hΘ hΦ')) (K + 1)
    fun k hk => ?_)
  rw [← hne k (by omega), zCycleSided_eq_trace direct Φ Θ Φ' (by omega)]

/-- **Corollary 46.8 (i).** Let `l ≥ 1` and let `Φ`, `Θ` be functions of `2l` bits that satisfy
the matchgate identities (27.mgi), with one of the two joinings fixed. If `F` is a square complex
matrix with `Z_k = tr (F^k)` for all large `k`, then the number of the nonzero eigenvalues of `F`,
counted with their algebraic multiplicities, is zero or a power of two, and there is `κ ≠ 0` such
that the multiset of these eigenvalues is invariant under `λ ↦ κ/λ`. -/
theorem coro_46_no_matchgates_criterion (hl : 1 ≤ l) (direct : Bool)
    {Φ Θ : Finset (Fin (2 * l)) → ℂ} (hΦ : CaiFuMatchgateIdentities Φ)
    (hΘ : CaiFuMatchgateIdentities Θ) {p : Type} [Fintype p] [DecidableEq p] (F : Matrix p p ℂ)
    (k₀ : ℕ) (h : ∀ k, k₀ ≤ k → zCycle l direct Φ Θ k = (F ^ k).trace) :
    CorollaryProperty (nonzeroSpectrum F) :=
  coro_46_no_matchgates_criterion_of (fun _ hA => productFormSpectrum_of_mem_matchgateClass hl hA)
    direct hΦ hΘ F k₀ h

/-- **Corollary 46.8 (ii) for `C₈`**: there are arbitrarily large `k` with `Z_k ≠ tr (C₈^k)`. -/
theorem coro_46_no_matchgates_c8 (hl : 1 ≤ l) (direct : Bool)
    {Φ Θ : Finset (Fin (2 * l)) → ℂ} (hΦ : CaiFuMatchgateIdentities Φ)
    (hΘ : CaiFuMatchgateIdentities Θ) (K : ℕ) :
    ∃ k, K ≤ k ∧ zCycle l direct Φ Θ k ≠ (c8Complex ^ k).trace :=
  coro_46_no_matchgates_c8_of (fun _ hA => productFormSpectrum_of_mem_matchgateClass hl hA)
    direct hΦ hΘ K

/-- **Corollary 46.8 (ii) for `bip(H₁₂^±)`**: there are arbitrarily large `k` with
`Z_k ≠ tr (bip(H₁₂^±)^k)`. -/
theorem coro_46_no_matchgates_paleyTwinnedDouble (hl : 1 ≤ l) (direct : Bool)
    {Φ Θ : Finset (Fin (2 * l)) → ℂ} (hΦ : CaiFuMatchgateIdentities Φ)
    (hΘ : CaiFuMatchgateIdentities Θ) (K : ℕ) :
    ∃ k, K ≤ k ∧ zCycle l direct Φ Θ k ≠ (paleyTwinnedDouble ^ k).trace :=
  coro_46_no_matchgates_paleyTwinnedDouble_of
    (fun _ hA => productFormSpectrum_of_mem_matchgateClass hl hA) direct hΦ hΘ K

/-- **Corollary 46.8 (iii)**: there are arbitrarily large `k` with
`Z'_k ≠ tr ((H₁₂^± (H₁₂^±)ᵀ)^k)`. -/
theorem coro_46_no_matchgates_sided (hl : 1 ≤ l) (direct : Bool)
    {Φ Θ Φ' : Finset (Fin (2 * l)) → ℂ} (hΦ : CaiFuMatchgateIdentities Φ)
    (hΘ : CaiFuMatchgateIdentities Θ) (hΦ' : CaiFuMatchgateIdentities Φ') (K : ℕ) :
    ∃ k, K ≤ k ∧ zCycleSided l direct Φ Θ Φ' k ≠ ((paleyTwinned * paleyTwinnedᵀ) ^ k).trace :=
  coro_46_no_matchgates_sided_of (fun _ hA => productFormSpectrum_of_mem_matchgateClass hl hA)
    direct hΦ hΘ hΦ' K

/-- **Corollary 46.8** (no matchgates on the cycles of `C₈` and of `bip(H₁₂^±)`). Let `l ≥ 1`, let
`Θ`, `Φ` and `Φ'` be functions of `2l` bits that satisfy the matchgate identities (27.mgi), and let
one of the two joinings be fixed (`direct`). Let `Z_k` be the contraction around the cycle of the
`2k` functions `Φ, Θ, Φ, Θ, …`, and `Z'_k` that of the `4k` functions `Φ, Θ, Φ', Θ°, …`.
(i) If `F` is a square complex matrix with `Z_k = tr (F^k)` for all large `k`, then the number of
the nonzero eigenvalues of `F` is zero or a power of two, and their multiset is invariant under
`λ ↦ κ/λ` for some `κ ≠ 0`. (ii) There are arbitrarily large `k` with `Z_k ≠ tr (C₈^k)`, and
arbitrarily large `k` with `Z_k ≠ tr (bip(H₁₂^±)^k)`. (iii) There are arbitrarily large `k` with
`Z'_k ≠ tr ((H₁₂^± (H₁₂^±)ᵀ)^k)`. -/
theorem corollary_46_8 (hl : 1 ≤ l) (direct : Bool) {Θ Φ Φ' : Finset (Fin (2 * l)) → ℂ}
    (hΘ : CaiFuMatchgateIdentities Θ) (hΦ : CaiFuMatchgateIdentities Φ)
    (hΦ' : CaiFuMatchgateIdentities Φ') :
    (∀ (p : Type) [Fintype p] [DecidableEq p] (F : Matrix p p ℂ) (k₀ : ℕ),
        (∀ k, k₀ ≤ k → zCycle l direct Φ Θ k = (F ^ k).trace) →
          CorollaryProperty (nonzeroSpectrum F)) ∧
      ((∀ K : ℕ, ∃ k, K ≤ k ∧ zCycle l direct Φ Θ k ≠ (c8Complex ^ k).trace) ∧
        ∀ K : ℕ, ∃ k, K ≤ k ∧ zCycle l direct Φ Θ k ≠ (paleyTwinnedDouble ^ k).trace) ∧
      ∀ K : ℕ, ∃ k, K ≤ k ∧
        zCycleSided l direct Φ Θ Φ' k ≠ ((paleyTwinned * paleyTwinnedᵀ) ^ k).trace :=
  ⟨fun _ _ _ F k₀ h => coro_46_no_matchgates_criterion hl direct hΦ hΘ F k₀ h,
    ⟨coro_46_no_matchgates_c8 hl direct hΦ hΘ,
      coro_46_no_matchgates_paleyTwinnedDouble hl direct hΦ hΘ⟩,
    coro_46_no_matchgates_sided hl direct hΦ hΘ hΦ'⟩

end SymPlGH.Paper.MatchgateCycles
