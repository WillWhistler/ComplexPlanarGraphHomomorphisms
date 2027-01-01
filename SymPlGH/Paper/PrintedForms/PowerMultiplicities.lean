module

public import SymPlGH.Paper.NormalForm.TypesForm
public import SymPlGH.Paper.ExponentialSumZeros
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The remark after Lemma 4.4: admissible multiplicities with a bound

Let a normal form, of a nonbipartite or of a bipartite block, have magnitudes whose
squares are positive rational numbers, and let `c` be a positive integer such that
every `c ρ_k²` is an integer. Let `h` be a common order of the phases, and let `𝒫`
be the set of the nonzero profiles of the classes at the degrees from `1` to `h`
(for a bipartite block, the pairs of a side and such a profile of that side). Then
for some integer `ν ≥ 0` that is at most `∑_{π ∈ 𝒫} (n(π) - 1)`, where `n(π)` is the
number of nonzero components of `π`, the multiplicities `n_k = (c ρ_k²)^ν` are
admissible (on both sides, for a bipartite block).

A profile is the function `r ↦ ∑_{ρ_k = r} θ_{(0,a,k)}^d` of the magnitudes `r`; its
components are its values at the magnitudes of the form.

The proof rests on the zeros of real exponential sums
(`ExponentialSums.card_zeros_lt_of_rpow_sum`), applied to a rational linear form that
does not vanish on a component of the profile.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open scoped BigOperators Classical

variable {K : Type} [Field K] [CharZero K]

/-! ### Exponential sums with distinct positive integer bases -/

/-- A sum `∑_{r ∈ S} π_r β_r^k` with a nonzero coefficient, distinct positive integer
bases, vanishes at no more than `n(π) - 1` integers `k`, where `n(π)` is the number
of nonzero coefficients. -/
theorem card_bad_exponents_le (S : Finset K) (π : K → K) (β : K → ℕ)
    (hne : ∃ r ∈ S, π r ≠ 0) (hpos : ∀ r ∈ S, 0 < β r) (hinj : Set.InjOn β S) (N : ℕ) :
    ((Finset.range N).filter fun k => ∑ r ∈ S, π r * (β r : K) ^ k = 0).card ≤
      (S.filter (π · ≠ 0)).card - 1 := by
  obtain ⟨r₀, hr₀, h0⟩ := hne
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℚ h0
  set s := S.filter fun r => f (π r) ≠ 0 with hsdef
  have hs : s.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨hr₀, hf⟩⟩
  have hsub : s ⊆ S.filter (π · ≠ 0) := by
    intro r hr
    obtain ⟨hrS, hfr⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hrS, fun h => hfr (by rw [h, map_zero])⟩
  set bad := (Finset.range N).filter fun k => ∑ r ∈ S, π r * (β r : K) ^ k = 0
  have hZ : ∀ τ ∈ bad.image (fun k : ℕ => (k : ℝ)),
      ∑ r ∈ s, ((f (π r) : ℚ) : ℝ) * ((β r : ℕ) : ℝ) ^ τ = 0 := by
    intro τ hτ
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hτ
    have hk0 := (Finset.mem_filter.mp hk).2
    have hq : ∑ r ∈ S, f (π r) * ((β r : ℚ)) ^ k = 0 := by
      have := congrArg f hk0
      rw [map_sum, map_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun r _ => ?_
      have e : π r * (β r : K) ^ k = ((β r : ℚ) ^ k) • π r := by
        rw [Rat.smul_def]; push_cast; ring
      rw [e, map_smul, smul_eq_mul, mul_comm]
    have hq' : ∑ r ∈ s, f (π r) * ((β r : ℚ)) ^ k = 0 := by
      rw [Finset.sum_subset (Finset.filter_subset _ S)]
      · exact hq
      · intro r hrS hrs
        have : f (π r) = 0 := by
          by_contra hfr
          exact hrs (Finset.mem_filter.mpr ⟨hrS, hfr⟩)
        rw [this, zero_mul]
    have := congrArg (fun x : ℚ => (x : ℝ)) hq'
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Real.rpow_natCast]
  have hlt := ExponentialSums.card_zeros_lt_of_rpow_sum s hs (fun r => ((β r : ℕ) : ℝ))
    (fun r hr => by exact_mod_cast hpos r (Finset.mem_filter.mp hr).1)
    (fun r hr r' hr' e => hinj (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr').1
      (by exact_mod_cast (show ((β r : ℕ) : ℝ) = β r' from e)))
    (fun r => ((f (π r) : ℚ) : ℝ)) (fun r hr => by exact_mod_cast (Finset.mem_filter.mp hr).2)
    _ hZ
  rw [Finset.card_image_of_injective _ Nat.cast_injective] at hlt
  have := Finset.card_le_card hsub
  omega

/-- **Some exponent is good for all sums at once.** For finitely many sums
`∑_{r ∈ S_i} π_i(r) β_i(r)^k`, each with a nonzero coefficient and distinct positive
integer bases, some `k ≤ ∑_i (n(π_i) - 1)` makes none of them vanish. -/
theorem exists_good_exponent_field {ι : Type} (P : Finset ι) (S : ι → Finset K)
    (π : ι → K → K) (β : ι → K → ℕ) (hne : ∀ i ∈ P, ∃ r ∈ S i, π i r ≠ 0)
    (hpos : ∀ i ∈ P, ∀ r ∈ S i, 0 < β i r) (hinj : ∀ i ∈ P, Set.InjOn (β i) (S i)) :
    ∃ k ≤ ∑ i ∈ P, (((S i).filter (π i · ≠ 0)).card - 1),
      ∀ i ∈ P, ∑ r ∈ S i, π i r * (β i r : K) ^ k ≠ 0 := by
  set N := ∑ i ∈ P, (((S i).filter (π i · ≠ 0)).card - 1)
  by_contra hno
  push Not at hno
  have hcover : Finset.range (N + 1) ⊆ P.biUnion fun i =>
      (Finset.range (N + 1)).filter fun k => ∑ r ∈ S i, π i r * (β i r : K) ^ k = 0 := by
    intro k hk
    obtain ⟨i, hi, hbad⟩ := hno k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hk, hbad⟩⟩
  have h1 := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have h2 : ∑ i ∈ P, ((Finset.range (N + 1)).filter fun k =>
      ∑ r ∈ S i, π i r * (β i r : K) ^ k = 0).card ≤ N :=
    Finset.sum_le_sum fun i hi =>
      card_bad_exponents_le (S i) (π i) (β i) (hne i hi) (hpos i hi) (hinj i hi) (N + 1)
  rw [Finset.card_range] at h1
  omega

/-! ### One side of a normal form -/

section Side

variable {e m t : ℕ} (phase : (Fin e → Fin 2) → Fin m → Fin t → K) (magnitude : Fin t → K)

/-- The magnitudes of a side. -/
def magnitudeSet : Finset K := Finset.univ.image magnitude

/-- The profiles of the classes `(0, a)` of a side at the degrees `1 ≤ d ≤ h` that are
not zero. -/
def nonzeroProfiles (h : ℕ) : Finset (K → K) :=
  ((Finset.Icc 1 h ×ˢ (Finset.univ : Finset (Fin m))).image
    fun p => phaseProfile phase magnitude 0 p.2 p.1).filter (· ≠ 0)

/-- `n(π)`: the number of nonzero components of a profile. -/
def profileSupportCard (π : K → K) : ℕ := ((magnitudeSet magnitude).filter (π · ≠ 0)).card

/-- The bound `∑_{π ∈ 𝒫} (n(π) - 1)` for one side. -/
def exponentBoundSide (h : ℕ) : ℕ :=
  ∑ π ∈ nonzeroProfiles phase magnitude h, (profileSupportCard magnitude π - 1)

omit [CharZero K] in
theorem phaseProfile_eq_zero_of_not_mem (s : Fin e → Fin 2) (a : Fin m) (d : ℕ) {r : K}
    (hr : r ∉ magnitudeSet magnitude) : phaseProfile phase magnitude s a d r = 0 := by
  unfold phaseProfile
  refine Finset.sum_eq_zero fun k _ => ?_
  refine ite_eq_right_of_eq_false _ _ (eq_false ?_)
  rintro rfl
  exact hr (Finset.mem_image_of_mem _ (Finset.mem_univ k))

omit [CharZero K] in
theorem exists_mem_ne_zero_of_ne_zero {a : Fin m} {d : ℕ}
    (hπ : phaseProfile phase magnitude 0 a d ≠ 0) :
    ∃ r ∈ magnitudeSet magnitude, phaseProfile phase magnitude 0 a d r ≠ 0 := by
  by_contra hno
  push Not at hno
  refine hπ (funext fun r => ?_)
  by_cases hr : r ∈ magnitudeSet magnitude
  · exact hno r hr
  · exact phaseProfile_eq_zero_of_not_mem phase magnitude 0 a d hr

/-- The bases `c ρ²` as a function of the magnitude. -/
def baseOf (base : Fin t → ℕ) (r : K) : ℕ :=
  if hr : ∃ k, magnitude k = r then base hr.choose else 1

omit [Field K] [CharZero K] in
theorem baseOf_magnitude (base : Fin t → ℕ)
    (hbase : ∀ k l, magnitude k = magnitude l → base k = base l) (k : Fin t) :
    baseOf magnitude base (magnitude k) = base k := by
  have hr : ∃ l, magnitude l = magnitude k := ⟨k, rfl⟩
  unfold baseOf
  rw [dite_eq_left_of_eq_true (eq_true hr)]
  exact hbase _ _ hr.choose_spec

omit [CharZero K] in
/-- The sum `∑_k n_k θ^d` with `n_k = base_k^ν` read through the profile. -/
theorem sum_pow_eq_profile (base : Fin t → ℕ)
    (hbase : ∀ k l, magnitude k = magnitude l → base k = base l) (ν : ℕ) (a : Fin m) (d : ℕ) :
    ∑ k, ((base k ^ ν : ℕ) : K) * phase 0 a k ^ d =
      ∑ r ∈ magnitudeSet magnitude,
        phaseProfile phase magnitude 0 a d r * (baseOf magnitude base r : K) ^ ν := by
  unfold phaseProfile
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_ite_eq (magnitudeSet magnitude) (magnitude k),
    ite_eq_left_of_eq_true _ _ (eq_true (show magnitude k ∈ magnitudeSet magnitude from
      Finset.mem_image_of_mem _ (Finset.mem_univ k))), baseOf_magnitude magnitude base hbase]
  push_cast
  ring

/-- **Admissibility from the degrees `1` to `h`.** -/
theorem admissible_of_good [NeZero t] (base : Fin t → ℕ) (hpos : ∀ k, 0 < base k)
    (hbase : ∀ k l, magnitude k = magnitude l → base k = base l) {h : ℕ} (hh : 0 < h)
    (hord : ∀ a k, phase 0 a k ^ h = 1) (ν : ℕ)
    (hgood : ∀ π ∈ nonzeroProfiles phase magnitude h,
      ∑ r ∈ magnitudeSet magnitude, π r * (baseOf magnitude base r : K) ^ ν ≠ 0) :
    AdmissibleMultiplicities phase magnitude (fun k => base k ^ ν) := by
  refine ⟨fun k => pow_pos (hpos k) ν, fun k l hkl => by show base k ^ ν = base l ^ ν; rw [hbase k l hkl],
    fun a d hd => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · simp only [pow_zero, mul_one]
    have : (0 : ℕ) < ∑ k, base k ^ ν :=
      Finset.sum_pos (fun k _ => pow_pos (hpos k) ν) Finset.univ_nonempty
    exact_mod_cast this.ne'
  set d' := (d - 1) % h + 1 with hd'
  have hdd : ∀ θ : K, θ ^ h = 1 → θ ^ d = θ ^ d' := by
    intro θ hθ
    have : d = h * ((d - 1) / h) + d' := by
      have := Nat.div_add_mod (d - 1) h
      omega
    rw [this, pow_add, pow_mul, hθ, one_pow, one_mul]
  have hprof : phaseProfile phase magnitude 0 a d = phaseProfile phase magnitude 0 a d' := by
    funext r
    unfold phaseProfile
    exact Finset.sum_congr rfl fun k _ => by rw [hdd _ (hord a k)]
  have hmem : phaseProfile phase magnitude 0 a d' ∈ nonzeroProfiles phase magnitude h := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(d', a), ?_, rfl⟩, hprof ▸ hd⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, Finset.mem_univ _⟩
    have := Nat.mod_lt (d - 1) hh
    omega
  have hsum := sum_pow_eq_profile phase magnitude base hbase ν a d'
  have hcast : ∀ k, ((base k ^ ν : ℕ) : K) = (base k : K) ^ ν := fun k => by push_cast; rfl
  simp only [hcast] at hsum
  simp only [Nat.cast_pow]
  rw [Finset.sum_congr rfl fun k _ => by rw [hdd _ (hord a k)], hsum]
  exact hgood _ hmem

/-- The integers `c ρ_k²`, positive, from the hypotheses on the magnitudes. -/
theorem exists_base {c : ℕ} (hc : 0 < c) (hq : ∀ k, ∃ q : ℚ, 0 < q ∧ magnitude k ^ 2 = q)
    (hint : ∀ k, ∃ z : ℤ, (c : K) * magnitude k ^ 2 = z) :
    ∃ base : Fin t → ℕ, (∀ k, 0 < base k) ∧ ∀ k, (base k : K) = c * magnitude k ^ 2 := by
  choose z hz using hint
  choose q hq0 hqk using hq
  have hzq : ∀ k, (z k : ℚ) = c * q k := fun k => by
    have := (hz k).symm.trans (by rw [hqk k])
    exact_mod_cast this
  have hzpos : ∀ k, 0 < z k := fun k => by
    have : (0 : ℚ) < z k := by rw [hzq k]; exact mul_pos (by exact_mod_cast hc) (hq0 k)
    exact_mod_cast this
  refine ⟨fun k => (z k).toNat, fun k => by show 0 < (z k).toNat; have := hzpos k; omega, fun k => ?_⟩
  show (((z k).toNat : ℕ) : K) = _
  rw [hz k]
  have : ((z k).toNat : ℤ) = z k := Int.toNat_of_nonneg (hzpos k).le
  exact_mod_cast this

theorem base_injOn (hred : MagnitudesReduced magnitude) (c : ℕ) (hc : 0 < c) (base : Fin t → ℕ)
    (hb : ∀ k, (base k : K) = c * magnitude k ^ 2) :
    Set.InjOn (baseOf magnitude base) (magnitudeSet magnitude) ∧
      ∀ k l, magnitude k = magnitude l → base k = base l := by
  have hbase : ∀ k l, magnitude k = magnitude l → base k = base l := fun k l hkl => by
    have : (base k : K) = base l := by rw [hb, hb, hkl]
    exact_mod_cast this
  refine ⟨?_, hbase⟩
  intro r hr r' hr' e
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hr'
  rw [baseOf_magnitude magnitude base hbase, baseOf_magnitude magnitude base hbase] at e
  have hsq : magnitude k ^ 2 = magnitude l ^ 2 := by
    have : (c : K) * magnitude k ^ 2 = c * magnitude l ^ 2 := by rw [← hb, ← hb, e]
    exact mul_left_cancel₀ (by exact_mod_cast hc.ne') this
  have hl := hred.1 l
  refine hred.2 k l (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, ?_⟩)
  rw [div_pow, hsq, div_self (pow_ne_zero 2 hl)]

end Side


/-! ### One term for each degree -/

section Degrees

variable {e m t : ℕ} {phase : (Fin e → Fin 2) → Fin m → Fin t → K} {magnitude : Fin t → K}

/-- The degrees `1 ≤ d ≤ h` that are not vanishing degrees. -/
def liveDegrees (phase : (Fin e → Fin 2) → Fin m → Fin t → K) (magnitude : Fin t → K) (h : ℕ) :
    Finset ℕ :=
  (Finset.Icc 1 h).filter fun d => d ∉ vanishingDegrees phase magnitude

/-- The bound `∑_d (n(π(d)) - 1)` over the degrees `1 ≤ d ≤ h` that are not vanishing,
with `π(d)` the vector of the profile law at `d`. -/
def degreeExponentBound (hP : ProfileLaw phase magnitude) (h : ℕ) : ℕ :=
  ∑ d ∈ liveDegrees phase magnitude h, (profileSupportCard magnitude (hP.vector d) - 1)

theorem ProfileLaw.exists_vector_ne_zero (hP : ProfileLaw phase magnitude) {d : ℕ}
    (hd : d ∉ vanishingDegrees phase magnitude) :
    ∃ r ∈ magnitudeSet magnitude, hP.vector d r ≠ 0 := by
  have hd' : ¬ ∀ a, phaseProfile phase magnitude 0 a d = 0 := hd
  push Not at hd'
  obtain ⟨a, ha⟩ := hd'
  obtain ⟨r, hr, hne⟩ := exists_mem_ne_zero_of_ne_zero phase magnitude ha
  refine ⟨r, hr, fun h0 => hne ?_⟩
  rw [hP.profile_eq, Pi.smul_apply, h0, smul_zero]

/-- A good exponent at the vector of each live degree is good at every nonzero profile
of a class at the degrees `1` to `h`. -/
theorem ProfileLaw.good_of_degrees (hP : ProfileLaw phase magnitude) (β : K → ℕ) (h ν : ℕ)
    (hdeg : ∀ d ∈ liveDegrees phase magnitude h,
      ∑ r ∈ magnitudeSet magnitude, hP.vector d r * (β r : K) ^ ν ≠ 0) :
    ∀ π ∈ nonzeroProfiles phase magnitude h,
      ∑ r ∈ magnitudeSet magnitude, π r * (β r : K) ^ ν ≠ 0 := by
  intro π hπ
  obtain ⟨hπ', hne⟩ := Finset.mem_filter.mp hπ
  obtain ⟨⟨d, a⟩, hda, rfl⟩ := Finset.mem_image.mp hπ'
  have hd1 := (Finset.mem_product.mp hda).1
  have hlive : d ∉ vanishingDegrees phase magnitude := fun hv => hne (hv a)
  have hε : hP.multiplier a d ≠ 0 := fun h0 => hne (by rw [hP.profile_eq, h0, zero_smul])
  rw [hP.profile_eq]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  exact mul_ne_zero hε (hdeg d (Finset.mem_filter.mpr ⟨hd1, hlive⟩))

end Degrees

/-! ### The remark after Lemma 4.4 -/

namespace NormalForm

variable {X : Type} {A : X → X → K} (F : NormalForm A)

/-- The bound `∑_{π ∈ 𝒫} (n(π) - 1)` of a normal form. -/
def exponentBound (h : ℕ) : ℕ := exponentBoundSide F.phase F.magnitude h

/-- **The second choice of admissible multiplicities** (the remark after Lemma 4.4),
nonbipartite blocks. Let the squares of the magnitudes be positive rational numbers,
let `c` be a positive integer such that every `c ρ_k²` is an integer, and let `h` be a
common order of the phases. Then for some integer `ν` with `0 ≤ ν ≤ ∑_{π ∈ 𝒫} (n(π) - 1)`
the multiplicities `n_k = (c ρ_k²)^ν` are admissible. -/
theorem exists_admissible_powerMultiplicity {c : ℕ} (hc : 0 < c)
    (hq : ∀ k, ∃ q : ℚ, 0 < q ∧ F.magnitude k ^ 2 = q)
    (hint : ∀ k, ∃ z : ℤ, (c : K) * F.magnitude k ^ 2 = z) {h : ℕ} (hh : 0 < h)
    (hord : ∀ a k, F.phase 0 a k ^ h = 1) :
    ∃ ν ≤ F.exponentBound h, ∃ n : Fin F.twins → ℕ,
      (∀ k, (n k : K) = ((c : K) * F.magnitude k ^ 2) ^ ν) ∧ F.Admissible n := by
  have : NeZero F.twins := ⟨F.twins_pos.ne'⟩
  obtain ⟨base, hpos, hb⟩ := exists_base F.magnitude hc hq hint
  obtain ⟨hinj, hbase⟩ := base_injOn F.magnitude F.magnitude_reduced c hc base hb
  obtain ⟨ν, hν, hgood⟩ := exists_good_exponent_field (nonzeroProfiles F.phase F.magnitude h)
    (fun _ => magnitudeSet F.magnitude) id (fun _ => baseOf F.magnitude base)
    (fun π hπ => by
      obtain ⟨hπ', hne⟩ := Finset.mem_filter.mp hπ
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hπ'
      exact exists_mem_ne_zero_of_ne_zero F.phase F.magnitude hne)
    (fun _ _ r hr => by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hr
      rw [baseOf_magnitude F.magnitude base hbase]; exact hpos k)
    (fun _ _ => hinj)
  refine ⟨ν, hν, fun k => base k ^ ν, fun k => by push_cast; rw [hb], ?_⟩
  exact admissible_of_good F.phase F.magnitude base hpos hbase hh hord ν hgood


/-- The bound of the remark after Lemma 4.4: `∑_d (n(π(d)) - 1)` over the degrees
`1 ≤ d ≤ h` that are not vanishing degrees. -/
def degreeBound (h : ℕ) : ℕ := degreeExponentBound F.profileLaw h

/-- **The second choice of admissible multiplicities** (the remark after Lemma 4.4),
nonbipartite blocks, as printed. Let the squares of the magnitudes be positive rational
numbers, let `c` be a positive integer such that every `c ρ_k²` is an integer, and let
`h` be a common order of the phases. Then for some integer `ν ≥ 0` that is at most the
sum of the numbers `n(π(d)) - 1` over the degrees `d` from `1` to `h` that are not
vanishing degrees, the multiplicities `n_k = (c ρ_k²)^ν` are admissible. -/
theorem exists_admissible_powerMultiplicity_printed {c : ℕ} (hc : 0 < c)
    (hq : ∀ k, ∃ q : ℚ, 0 < q ∧ F.magnitude k ^ 2 = q)
    (hint : ∀ k, ∃ z : ℤ, (c : K) * F.magnitude k ^ 2 = z) {h : ℕ} (hh : 0 < h)
    (hord : ∀ a k, F.phase 0 a k ^ h = 1) :
    ∃ ν ≤ F.degreeBound h, ∃ n : Fin F.twins → ℕ,
      (∀ k, (n k : K) = ((c : K) * F.magnitude k ^ 2) ^ ν) ∧ F.Admissible n := by
  have : NeZero F.twins := ⟨F.twins_pos.ne'⟩
  obtain ⟨base, hpos, hb⟩ := exists_base F.magnitude hc hq hint
  obtain ⟨hinj, hbase⟩ := base_injOn F.magnitude F.magnitude_reduced c hc base hb
  obtain ⟨ν, hν, hgood⟩ := exists_good_exponent_field (liveDegrees F.phase F.magnitude h)
    (fun _ => magnitudeSet F.magnitude) F.profileLaw.vector (fun _ => baseOf F.magnitude base)
    (fun d hd => F.profileLaw.exists_vector_ne_zero (Finset.mem_filter.mp hd).2)
    (fun _ _ r hr => by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hr
      rw [baseOf_magnitude F.magnitude base hbase]; exact hpos k)
    (fun _ _ => hinj)
  refine ⟨ν, hν, fun k => base k ^ ν, fun k => by push_cast; rw [hb], ?_⟩
  exact admissible_of_good F.phase F.magnitude base hpos hbase hh hord ν
    (F.profileLaw.good_of_degrees _ h ν hgood)

end NormalForm

namespace BipartiteNormalForm

variable {L R : Type} {B : L → R → K} (F : BipartiteNormalForm B)

/-- The set `𝒫` of a bipartite normal form: the pairs of a side (`0` for the rows, `1`
for the columns) and a nonzero profile of a class of that side at a degree
`1 ≤ d ≤ h`. -/
def sidedProfiles (h : ℕ) : Finset (Fin 2 × (K → K)) :=
  (nonzeroProfiles F.rowPhase F.rowMagnitude h).image (fun π => (0, π)) ∪
    (nonzeroProfiles F.colPhase F.colMagnitude h).image (fun π => (1, π))

/-- The magnitudes of a side. -/
def sideMagnitudes (s : Fin 2) : Finset K :=
  if s = 0 then magnitudeSet F.rowMagnitude else magnitudeSet F.colMagnitude

/-- The bound `∑_{(side, π) ∈ 𝒫} (n(π) - 1)` of a bipartite normal form. -/
def exponentBound (h : ℕ) : ℕ :=
  ∑ i ∈ F.sidedProfiles h, (((F.sideMagnitudes i.1).filter (i.2 · ≠ 0)).card - 1)

/-- **The second choice of admissible multiplicities** (the remark after Lemma 4.4),
bipartite blocks. Let the squares of the magnitudes of both sides be positive
rational numbers, let `c` be a positive integer such that every `c ρ²` is an integer,
and let `h` be a common order of the phases of both sides. Then for some integer `ν`
with `0 ≤ ν ≤ ∑_{π ∈ 𝒫} (n(π) - 1)` the multiplicities `(c ρ²)^ν` are admissible on
both sides. -/
theorem exists_admissible_powerMultiplicity {c : ℕ} (hc : 0 < c)
    (hq : ∀ k, ∃ q : ℚ, 0 < q ∧ F.rowMagnitude k ^ 2 = q)
    (hq' : ∀ k, ∃ q : ℚ, 0 < q ∧ F.colMagnitude k ^ 2 = q)
    (hint : ∀ k, ∃ z : ℤ, (c : K) * F.rowMagnitude k ^ 2 = z)
    (hint' : ∀ k, ∃ z : ℤ, (c : K) * F.colMagnitude k ^ 2 = z) {h : ℕ} (hh : 0 < h)
    (hord : ∀ a k, F.rowPhase 0 a k ^ h = 1) (hord' : ∀ a k, F.colPhase 0 a k ^ h = 1) :
    ∃ ν ≤ F.exponentBound h, ∃ (n : Fin F.rowTwins → ℕ) (n' : Fin F.colTwins → ℕ),
      (∀ k, (n k : K) = ((c : K) * F.rowMagnitude k ^ 2) ^ ν) ∧
      (∀ k, (n' k : K) = ((c : K) * F.colMagnitude k ^ 2) ^ ν) ∧
      F.RowAdmissible n ∧ F.ColAdmissible n' := by
  have : NeZero F.rowTwins := ⟨F.rowTwins_pos.ne'⟩
  have : NeZero F.colTwins := ⟨F.colTwins_pos.ne'⟩
  obtain ⟨base, hpos, hb⟩ := exists_base F.rowMagnitude hc hq hint
  obtain ⟨base', hpos', hb'⟩ := exists_base F.colMagnitude hc hq' hint'
  obtain ⟨hinj, hbase⟩ := base_injOn F.rowMagnitude F.rowMagnitude_reduced c hc base hb
  obtain ⟨hinj', hbase'⟩ := base_injOn F.colMagnitude F.colMagnitude_reduced c hc base' hb'
  let β : Fin 2 × (K → K) → K → ℕ := fun i =>
    if i.1 = 0 then baseOf F.rowMagnitude base else baseOf F.colMagnitude base'
  have hmem : ∀ i ∈ F.sidedProfiles h, (i.1 = 0 ∧ i.2 ∈ nonzeroProfiles F.rowPhase F.rowMagnitude h)
      ∨ (i.1 = 1 ∧ i.2 ∈ nonzeroProfiles F.colPhase F.colMagnitude h) := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hi
      exact Or.inl ⟨rfl, hπ⟩
    · obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hi
      exact Or.inr ⟨rfl, hπ⟩
  have hne : ∀ {e m t : ℕ} (phase : (Fin e → Fin 2) → Fin m → Fin t → K) (mag : Fin t → K)
      (π : K → K), π ∈ nonzeroProfiles phase mag h → ∃ r ∈ magnitudeSet mag, π r ≠ 0 := by
    intro e m t phase mag π hπ
    obtain ⟨hπ', hne⟩ := Finset.mem_filter.mp hπ
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hπ'
    exact exists_mem_ne_zero_of_ne_zero phase mag hne
  obtain ⟨ν, hν, hgood⟩ := exists_good_exponent_field (F.sidedProfiles h)
    (fun i => F.sideMagnitudes i.1) (fun i => i.2) β
    (fun i hi => by
      rcases hmem i hi with ⟨h0, hπ⟩ | ⟨h1, hπ⟩
      · simpa [sideMagnitudes, h0] using hne _ _ _ hπ
      · simpa [sideMagnitudes, h1] using hne _ _ _ hπ)
    (fun i hi r hr => by
      rcases hmem i hi with ⟨h0, -⟩ | ⟨h1, -⟩
      · simp only [sideMagnitudes, h0, ↓reduceIte] at hr
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hr
        simp only [β, h0, ↓reduceIte]
        rw [baseOf_magnitude F.rowMagnitude base hbase]; exact hpos k
      · simp only [sideMagnitudes, h1, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte] at hr
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hr
        simp only [β, h1, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
        rw [baseOf_magnitude F.colMagnitude base' hbase']; exact hpos' k)
    (fun i hi => by
      rcases hmem i hi with ⟨h0, -⟩ | ⟨h1, -⟩
      · simpa [β, sideMagnitudes, h0] using hinj
      · simpa [β, sideMagnitudes, h1] using hinj')
  refine ⟨ν, hν, fun k => base k ^ ν, fun k => base' k ^ ν, fun k => by push_cast; rw [hb],
    fun k => by push_cast; rw [hb'], ?_, ?_⟩
  · refine admissible_of_good F.rowPhase F.rowMagnitude base hpos hbase hh hord ν fun π hπ => ?_
    have := hgood (0, π) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hπ))
    simpa [β, sideMagnitudes] using this
  · refine admissible_of_good F.colPhase F.colMagnitude base' hpos' hbase' hh hord' ν fun π hπ => ?_
    have := hgood (1, π) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hπ))
    simpa [β, sideMagnitudes] using this


/-- The bound of the remark after Lemma 4.4 for a bipartite block: the sum of the
numbers `n(π(d)) - 1` over the live degrees `1 ≤ d ≤ h` of the rows, and of the numbers
`n(π'(d)) - 1` over those of the columns. -/
def degreeBound (h : ℕ) : ℕ :=
  degreeExponentBound F.rowProfileLaw h + degreeExponentBound F.colProfileLaw h

/-- **The second choice of admissible multiplicities** (the remark after Lemma 4.4),
bipartite blocks, as printed: `c` is taken for both sides, and `ν` is at most the sum,
over the degrees `1 ≤ d ≤ h` of each side that are not vanishing degrees of that side,
of `n(π(d)) - 1` with the profiles `π(d)` and `π'(d)` of the two sides. -/
theorem exists_admissible_powerMultiplicity_printed {c : ℕ} (hc : 0 < c)
    (hq : ∀ k, ∃ q : ℚ, 0 < q ∧ F.rowMagnitude k ^ 2 = q)
    (hq' : ∀ k, ∃ q : ℚ, 0 < q ∧ F.colMagnitude k ^ 2 = q)
    (hint : ∀ k, ∃ z : ℤ, (c : K) * F.rowMagnitude k ^ 2 = z)
    (hint' : ∀ k, ∃ z : ℤ, (c : K) * F.colMagnitude k ^ 2 = z) {h : ℕ} (hh : 0 < h)
    (hord : ∀ a k, F.rowPhase 0 a k ^ h = 1) (hord' : ∀ a k, F.colPhase 0 a k ^ h = 1) :
    ∃ ν ≤ F.degreeBound h, ∃ (n : Fin F.rowTwins → ℕ) (n' : Fin F.colTwins → ℕ),
      (∀ k, (n k : K) = ((c : K) * F.rowMagnitude k ^ 2) ^ ν) ∧
      (∀ k, (n' k : K) = ((c : K) * F.colMagnitude k ^ 2) ^ ν) ∧
      F.RowAdmissible n ∧ F.ColAdmissible n' := by
  have : NeZero F.rowTwins := ⟨F.rowTwins_pos.ne'⟩
  have : NeZero F.colTwins := ⟨F.colTwins_pos.ne'⟩
  obtain ⟨base, hpos, hb⟩ := exists_base F.rowMagnitude hc hq hint
  obtain ⟨base', hpos', hb'⟩ := exists_base F.colMagnitude hc hq' hint'
  obtain ⟨hinj, hbase⟩ := base_injOn F.rowMagnitude F.rowMagnitude_reduced c hc base hb
  obtain ⟨hinj', hbase'⟩ := base_injOn F.colMagnitude F.colMagnitude_reduced c hc base' hb'
  obtain ⟨ν, hν, hgood⟩ := exists_good_exponent_field
    ((liveDegrees F.rowPhase F.rowMagnitude h).disjSum (liveDegrees F.colPhase F.colMagnitude h))
    (Sum.elim (fun _ => magnitudeSet F.rowMagnitude) (fun _ => magnitudeSet F.colMagnitude))
    (Sum.elim F.rowProfileLaw.vector F.colProfileLaw.vector)
    (Sum.elim (fun _ => baseOf F.rowMagnitude base) (fun _ => baseOf F.colMagnitude base'))
    (by
      rintro (d | d) hd <;> simp only [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hd
      · exact F.rowProfileLaw.exists_vector_ne_zero (Finset.mem_filter.mp hd).2
      · exact F.colProfileLaw.exists_vector_ne_zero (Finset.mem_filter.mp hd).2)
    (by
      rintro (d | d) - r hr
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hr
        simp only [Sum.elim_inl]
        rw [baseOf_magnitude F.rowMagnitude base hbase]; exact hpos k
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hr
        simp only [Sum.elim_inr]
        rw [baseOf_magnitude F.colMagnitude base' hbase']; exact hpos' k)
    (by
      rintro (d | d) -
      · exact hinj
      · exact hinj')
  have hν' : ν ≤ F.degreeBound h := by
    refine hν.trans_eq ?_
    rw [Finset.sum_disjSum]
    rfl
  refine ⟨ν, hν', fun k => base k ^ ν, fun k => base' k ^ ν, fun k => by push_cast; rw [hb],
    fun k => by push_cast; rw [hb'], ?_, ?_⟩
  · exact admissible_of_good F.rowPhase F.rowMagnitude base hpos hbase hh hord ν
      (F.rowProfileLaw.good_of_degrees _ h ν fun d hd =>
        hgood (Sum.inl d) (Finset.inl_mem_disjSum.mpr hd))
  · exact admissible_of_good F.colPhase F.colMagnitude base' hpos' hbase' hh hord' ν
      (F.colProfileLaw.good_of_degrees _ h ν fun d hd =>
        hgood (Sum.inr d) (Finset.inr_mem_disjSum.mpr hd))

end BipartiteNormalForm

end SymPlGH.Paper
