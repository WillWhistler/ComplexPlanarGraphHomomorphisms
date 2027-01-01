module

public import SymPlGH.Paper.WithoutMagnitudes
public import SymPlGH.Paper.ExponentialSumZeros
public import SymPlGH.Structure.Lift.ProfileLevels

@[expose] public section

attribute [local simp] Function.swap

/-!
# A bound for the exponent of the admissible multiplicities

Section 20.3. Let `c` be a positive integer such that `c ρ²` is an integer for every magnitude
`ρ` of either side of a table without zero entry, and let `h` be a common order of the relative
phases of both sides. The multiplicities `n_ρ = (c ρ²)^k` are admissible on both sides for some
integer `k` with `0 ≤ k ≤ ∑_{π ∈ 𝒫} (n(π) - 1)`, where `𝒫` is the set of the nonzero profiles
`π_C(d)` and `π'_{C'}(d)` of the twin classes of both sides at the degrees `1 ≤ d ≤ h`, read as
vectors indexed by the magnitudes, and `n(π)` is the number of nonzero components of `π`.

* `magnitudeProfile B x d` is the profile of the twin class of the row `x` at the degree `d`,
  indexed by the magnitudes: the component at `levelMagnitude B L` is `rowProfile B x d L`.
* `powerMultiplicity c k ρ` is `(c ρ²)^k` (for `c ρ²` a natural number).
* `exponentProfiles B h` is the set `𝒫`, and `exponentBound B h = ∑_{π ∈ 𝒫} (n(π) - 1)`.
* `exists_good_exponent`: for a finite set of nonzero finitely supported complex vectors and
  distinct positive integer bases on their supports, some `k ≤ ∑ (n(π) - 1)` makes no sum
  `∑_ρ π_ρ β_ρ^k` vanish. It rests on the zeros of real exponential sums
  (`ExponentialSums.card_zeros_lt_of_rpow_sum`).
* `exists_admissible_powerMultiplicity`: the bound for the exponent.
-/

noncomputable section

namespace SymPlGH.Paper.Magnitudes

open SymPlGH.Structure
open scoped BigOperators

variable {l r : ℕ}

/-! ### Profiles indexed by the magnitudes -/

/-- **The profile of a twin class, indexed by the magnitudes**: the profile of the class of the
row `x` at the degree `d`, as a finitely supported vector whose component at the magnitude
`levelMagnitude B L` is the component `rowProfile B x d L` at the squared row norm `L`. -/
def magnitudeProfile (B : Fin l → Fin r → ℂ) (x : Fin l) (d : ℕ) : ℝ →₀ ℂ :=
  ∑ L ∈ Finset.univ.image (rowLevel B), Finsupp.single (levelMagnitude B L) (rowProfile B x d L)

/-- **The multiplicities `n_ρ = (c ρ²)^k`.** The base is `⌊c ρ²⌋₊`, which is `c ρ²` when this
is a natural number. -/
def powerMultiplicity (c k : ℕ) (ρ : ℝ) : ℕ :=
  ⌊(c : ℝ) * ρ ^ 2⌋₊ ^ k

open Classical in
/-- **The set `𝒫` of the bound for the exponent**: the nonzero vectors among the profiles,
indexed by the magnitudes, of the twin classes of the rows and of the columns at the degrees
`1 ≤ d ≤ h`. -/
def exponentProfiles (B : Fin l → Fin r → ℂ) (h : ℕ) : Finset (ℝ →₀ ℂ) :=
  ((Finset.Icc 1 h ×ˢ (Finset.univ : Finset (Fin l))).image
      (fun p => magnitudeProfile B p.2 p.1) ∪
    (Finset.Icc 1 h ×ˢ (Finset.univ : Finset (Fin r))).image
      (fun p => magnitudeProfile (transposeTable B) p.2 p.1)).filter (· ≠ 0)

/-- **The bound for the exponent**: `∑_{π ∈ 𝒫} (n(π) - 1)`, where `n(π)` is the number of
nonzero components of `π`. -/
def exponentBound (B : Fin l → Fin r → ℂ) (h : ℕ) : ℕ :=
  ∑ π ∈ exponentProfiles B h, (π.support.card - 1)

/-! ### Bad exponents -/

/-- A part (real or imaginary) of a complex sum `∑_ρ π_ρ β_ρ^k` that vanishes at the integers
of `K`, with the part of some component nonzero, has fewer zeros than the support of `π`. -/
theorem card_bad_lt_of_part (π : ℝ →₀ ℂ) (β : ℝ → ℕ) (hpos : ∀ ρ ∈ π.support, 0 < β ρ)
    (hinj : Set.InjOn β π.support) (f : ℂ →ₗ[ℝ] ℝ) (hf : ∃ ρ ∈ π.support, f (π ρ) ≠ 0)
    (K : Finset ℕ) (hK : ∀ k ∈ K, ∑ ρ ∈ π.support, π ρ * ((β ρ ^ k : ℕ) : ℂ) = 0) :
    K.card < π.support.card := by
  classical
  set s := π.support.filter (fun ρ => f (π ρ) ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨ρ, hρ, hfρ⟩ := hf
    exact ⟨ρ, Finset.mem_filter.mpr ⟨hρ, hfρ⟩⟩
  have hsub : s ⊆ π.support := Finset.filter_subset _ _
  have hZ : ∀ τ ∈ K.image (Nat.cast : ℕ → ℝ),
      ∑ ρ ∈ s, f (π ρ) * ((β ρ : ℝ)) ^ τ = 0 := by
    intro τ hτ
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hτ
    have e1 : ∑ ρ ∈ s, f (π ρ) * ((β ρ : ℝ)) ^ (k : ℝ) =
        ∑ ρ ∈ π.support, f (π ρ) * ((β ρ : ℝ)) ^ (k : ℝ) := by
      refine Finset.sum_filter_of_ne fun ρ _ hne => ?_
      exact left_ne_zero_of_mul hne
    have e2 : ∑ ρ ∈ π.support, f (π ρ) * ((β ρ : ℝ)) ^ (k : ℝ) =
        f (∑ ρ ∈ π.support, π ρ * ((β ρ ^ k : ℕ) : ℂ)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      have : π ρ * ((β ρ ^ k : ℕ) : ℂ) = ((β ρ ^ k : ℕ) : ℝ) • π ρ := by
        rw [Complex.real_smul]
        push_cast
        ring
      rw [this, map_smul, smul_eq_mul, Real.rpow_natCast]
      push_cast
      ring
    rw [e1, e2, hK k hk, map_zero]
  have hlt := ExponentialSums.card_zeros_lt_of_rpow_sum s hs (fun ρ => (β ρ : ℝ))
    (fun ρ hρ => by exact_mod_cast hpos ρ (hsub hρ))
    (fun ρ hρ ρ' hρ' e => hinj (hsub hρ) (hsub hρ') (Nat.cast_injective e))
    (fun ρ => f (π ρ)) (fun ρ hρ => (Finset.mem_filter.mp hρ).2) _ hZ
  rw [Finset.card_image_of_injective _ Nat.cast_injective] at hlt
  exact lt_of_lt_of_le hlt (Finset.card_le_card hsub)

/-- **At most `n(π) - 1` exponents are bad for `π`.** For a nonzero finitely supported complex
vector `π` and distinct positive integer bases `β_ρ` on its support, at most `n(π) - 1`
natural numbers `k` satisfy `∑_ρ π_ρ β_ρ^k = 0`. -/
theorem card_bad_le (π : ℝ →₀ ℂ) (hπ : π ≠ 0) (β : ℝ → ℕ) (hpos : ∀ ρ ∈ π.support, 0 < β ρ)
    (hinj : Set.InjOn β π.support) (K : Finset ℕ)
    (hK : ∀ k ∈ K, ∑ ρ ∈ π.support, π ρ * ((β ρ ^ k : ℕ) : ℂ) = 0) :
    K.card ≤ π.support.card - 1 := by
  obtain ⟨ρ₀, hρ₀⟩ := Finsupp.support_nonempty_iff.mpr hπ
  have hne : π ρ₀ ≠ 0 := Finsupp.mem_support_iff.mp hρ₀
  have hpart : ∃ f : ℂ →ₗ[ℝ] ℝ, ∃ ρ ∈ π.support, f (π ρ) ≠ 0 := by
    by_cases hre : (π ρ₀).re = 0
    · refine ⟨Complex.imLm, ρ₀, hρ₀, ?_⟩
      intro him
      exact hne (Complex.ext hre him)
    · exact ⟨Complex.reLm, ρ₀, hρ₀, hre⟩
  obtain ⟨f, hf⟩ := hpart
  have := card_bad_lt_of_part π β hpos hinj f hf K hK
  omega

/-- **Some exponent is bad for no member.** For a finite set `P` of nonzero finitely supported
complex vectors and distinct positive integer bases `β_ρ` on their supports, some
`k ≤ ∑_{π ∈ P} (n(π) - 1)` makes `∑_ρ π_ρ β_ρ^k` nonzero for every `π ∈ P`. -/
theorem exists_good_exponent (P : Finset (ℝ →₀ ℂ)) (hP : ∀ π ∈ P, π ≠ 0) (β : ℝ → ℕ)
    (hpos : ∀ π ∈ P, ∀ ρ ∈ π.support, 0 < β ρ) (hinj : ∀ π ∈ P, Set.InjOn β π.support) :
    ∃ k ≤ ∑ π ∈ P, (π.support.card - 1),
      ∀ π ∈ P, ∑ ρ ∈ π.support, π ρ * ((β ρ ^ k : ℕ) : ℂ) ≠ 0 := by
  classical
  set N := ∑ π ∈ P, (π.support.card - 1)
  by_contra hno
  push Not at hno
  have hcover : Finset.range (N + 1) ⊆ P.biUnion fun π =>
      (Finset.range (N + 1)).filter fun k => ∑ ρ ∈ π.support, π ρ * ((β ρ ^ k : ℕ) : ℂ) = 0 := by
    intro k hk
    obtain ⟨π, hπ, hbad⟩ := hno k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    exact Finset.mem_biUnion.mpr ⟨π, hπ, Finset.mem_filter.mpr ⟨hk, hbad⟩⟩
  have h1 := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have h2 : ∑ π ∈ P, ((Finset.range (N + 1)).filter fun k =>
      ∑ ρ ∈ π.support, π ρ * ((β ρ ^ k : ℕ) : ℂ) = 0).card ≤ N :=
    Finset.sum_le_sum fun π hπ => card_bad_le π (hP π hπ) β (hpos π hπ) (hinj π hπ) _
      fun k hk => (Finset.mem_filter.mp hk).2
  rw [Finset.card_range] at h1
  omega

/-! ### The profiles of one side -/

section Side

variable {A : Fin l → Fin r → ℂ}

theorem rowLevel_nonneg (A : Fin l → Fin r → ℂ) (x : Fin l) : 0 ≤ rowLevel A x :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- The magnitudes of distinct squared row norms are distinct. -/
theorem levelMagnitude_injOn (hl : 0 < l) (hr : 0 < r) (live : ∀ x y, A x y ≠ 0) :
    Set.InjOn (levelMagnitude A) (Finset.univ.image (rowLevel A) : Set ℝ) := by
  intro L hL L' hL' e
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hL)
  obtain ⟨x', -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hL')
  have hm : Real.sqrt (minRowLevel A) ≠ 0 :=
    (Real.sqrt_pos.mpr (minRowLevel_pos hl hr live)).ne'
  unfold levelMagnitude at e
  rw [div_left_inj' hm] at e
  exact (Real.sqrt_inj (rowLevel_nonneg A x) (rowLevel_nonneg A x')).mp e

/-- The profile vanishes outside the squared row norms of the table. -/
theorem rowProfile_eq_zero_of_notMem (x : Fin l) (d : ℕ) {L : ℝ}
    (hL : L ∉ Finset.univ.image (rowLevel A)) : rowProfile A x d L = 0 := by
  classical
  unfold rowProfile
  refine Finset.sum_eq_zero fun x' _ => ?_
  split_ifs with hc
  · obtain ⟨-, rfl⟩ := hc
    exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hL
  · rfl

/-- The component of `magnitudeProfile` at the magnitude of a squared row norm. -/
theorem magnitudeProfile_apply_levelMagnitude (hl : 0 < l) (hr : 0 < r)
    (live : ∀ x y, A x y ≠ 0) (x : Fin l) (d : ℕ) {L : ℝ}
    (hL : L ∈ Finset.univ.image (rowLevel A)) :
    magnitudeProfile A x d (levelMagnitude A L) = rowProfile A x d L := by
  classical
  unfold magnitudeProfile
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single L]
  · exact Finsupp.single_eq_same
  · intro L' hL' hne
    rw [Finsupp.single_eq_of_ne]
    intro e
    exact hne (levelMagnitude_injOn hl hr live hL' hL e.symm)
  · intro h
    exact absurd hL h

/-- A nonzero profile is a nonzero vector indexed by the magnitudes. -/
theorem magnitudeProfile_ne_zero (hl : 0 < l) (hr : 0 < r) (live : ∀ x y, A x y ≠ 0)
    {x : Fin l} {d : ℕ} (hne : rowProfile A x d ≠ 0) : magnitudeProfile A x d ≠ 0 := by
  classical
  intro h0
  apply hne
  funext L
  by_cases hL : L ∈ Finset.univ.image (rowLevel A)
  · rw [← magnitudeProfile_apply_levelMagnitude hl hr live x d hL, h0]
    rfl
  · exact rowProfile_eq_zero_of_notMem x d hL

/-- The sum in the condition of admissibility, read on the vector indexed by the magnitudes. -/
theorem sum_support_magnitudeProfile (x : Fin l) (d : ℕ) (w : ℝ → ℂ) :
    ∑ ρ ∈ (magnitudeProfile A x d).support, magnitudeProfile A x d ρ * w ρ =
      ∑ L ∈ Finset.univ.image (rowLevel A), w (levelMagnitude A L) * rowProfile A x d L := by
  change (magnitudeProfile A x d).sum (fun ρ a => a * w ρ) = _
  unfold magnitudeProfile
  rw [← Finsupp.sum_finsetSum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [Finsupp.sum_single_index (zero_mul _), mul_comm]

/-- Every component of the support of `magnitudeProfile` is the magnitude of a row. -/
theorem mem_support_magnitudeProfile {x : Fin l} {d : ℕ} {ρ : ℝ}
    (hρ : ρ ∈ (magnitudeProfile A x d).support) : ∃ x', ρ = magnitude A x' := by
  classical
  unfold magnitudeProfile at hρ
  obtain ⟨L, hL, hρL⟩ := Finsupp.mem_support_finsetSum ρ hρ
  obtain ⟨x', -, rfl⟩ := Finset.mem_image.mp hL
  exact ⟨x', Finset.mem_singleton.mp (Finsupp.support_single_subset hρL)⟩

/-- With `h` a common order of the relative phases, the profile at any degree is the profile at
a degree between `1` and `h`. -/
theorem exists_rowProfile_eq_Icc {h : ℕ} (hh : 0 < h) (ord : ∀ x, rowPhase A x ^ h = 1)
    (x : Fin l) (d : ℕ) : ∃ d' ∈ Finset.Icc 1 h, rowProfile A x d = rowProfile A x d' := by
  set d' := if d % h = 0 then h else d % h
  have hd' : d' ∈ Finset.Icc 1 h := by
    simp only [d', Finset.mem_Icc]
    split_ifs with h0
    · exact ⟨hh, le_rfl⟩
    · exact ⟨Nat.pos_of_ne_zero h0, (Nat.mod_lt d hh).le⟩
  have hpow : ∀ x', rowPhase A x' ^ d = rowPhase A x' ^ d' := by
    intro x'
    rw [pow_eq_pow_mod d (ord x')]
    simp only [d']
    split_ifs with h0
    · rw [h0, pow_zero, ord x']
    · rfl
  refine ⟨d', hd', ?_⟩
  unfold rowProfile
  simp only [hpow]

/-- The base `⌊c ρ²⌋₊` of a positive `ρ` with `c ρ²` an integer is `c ρ²`, and is positive. -/
theorem floor_base_of_int {c : ℕ} (hc : 0 < c) {ρ : ℝ} (hρ : 0 < ρ)
    (hint : ∃ m : ℤ, (c : ℝ) * ρ ^ 2 = m) :
    ((⌊(c : ℝ) * ρ ^ 2⌋₊ : ℕ) : ℝ) = (c : ℝ) * ρ ^ 2 ∧ 0 < ⌊(c : ℝ) * ρ ^ 2⌋₊ := by
  obtain ⟨m, hm⟩ := hint
  have hpos : (0 : ℝ) < (c : ℝ) * ρ ^ 2 := mul_pos (by exact_mod_cast hc) (pow_pos hρ 2)
  have hm0 : 0 ≤ m := by
    have : (0 : ℝ) < m := hm ▸ hpos
    exact_mod_cast this.le
  have hcast : (c : ℝ) * ρ ^ 2 = ((m.toNat : ℕ) : ℝ) := by
    rw [hm]
    exact_mod_cast (Int.toNat_of_nonneg hm0).symm
  rw [hcast, Nat.floor_natCast]
  refine ⟨rfl, ?_⟩
  have : (0 : ℝ) < ((m.toNat : ℕ) : ℝ) := hcast ▸ hpos
  exact_mod_cast this

/-- **One side.** If `c ρ²` is an integer for every magnitude of a table without zero entry, `h`
is a common order of its relative phases, and the exponent `k` makes `∑_ρ π_ρ (c ρ²)^k` nonzero
for every member `π` of a set containing the nonzero profiles of its twin classes at the
degrees `1 ≤ d ≤ h`, then the multiplicities `(c ρ²)^k` are admissible. -/
theorem admissible_powerMultiplicity_of_good (hl : 0 < l) (hr : 0 < r)
    (live : ∀ x y, A x y ≠ 0) {h : ℕ} (hh : 0 < h) (ord : ∀ x, rowPhase A x ^ h = 1) {c : ℕ}
    (hc : 0 < c) (hint : ∀ x, ∃ m : ℤ, (c : ℝ) * magnitude A x ^ 2 = m) (P : Finset (ℝ →₀ ℂ))
    (hP : ∀ x, ∀ d ∈ Finset.Icc 1 h, magnitudeProfile A x d ≠ 0 → magnitudeProfile A x d ∈ P)
    (k : ℕ) (hk : ∀ π ∈ P, ∑ ρ ∈ π.support, π ρ * ((⌊(c : ℝ) * ρ ^ 2⌋₊ ^ k : ℕ) : ℂ) ≠ 0) :
    Admissible A (powerMultiplicity c k) := by
  refine ⟨fun x => ?_, fun x d hne => ?_⟩
  · exact pow_pos (floor_base_of_int hc (magnitude_pos hl hr live x) (hint x)).2 k
  · obtain ⟨d', hd', heq⟩ := exists_rowProfile_eq_Icc hh ord x d
    rw [heq] at hne ⊢
    have hm := magnitudeProfile_ne_zero hl hr live hne
    have := hk _ (hP x d' hd' hm)
    rw [sum_support_magnitudeProfile] at this
    exact this

end Side

/-! ### The bound for the exponent -/

/-- The magnitudes in the support of a member of `𝒫` are magnitudes of a row or of a column. -/
theorem mem_support_of_mem_exponentProfiles {B : Fin l → Fin r → ℂ} {h : ℕ} {π : ℝ →₀ ℂ}
    (hπ : π ∈ exponentProfiles B h) {ρ : ℝ} (hρ : ρ ∈ π.support) :
    (∃ x, ρ = magnitude B x) ∨ ∃ y, ρ = magnitude (transposeTable B) y := by
  classical
  unfold exponentProfiles at hπ
  rcases Finset.mem_union.mp (Finset.mem_filter.mp hπ).1 with hm | hm
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hm
    exact Or.inl (mem_support_magnitudeProfile hρ)
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hm
    exact Or.inr (mem_support_magnitudeProfile hρ)

/-- **A bound for the exponent** (Section 20.3). Let `B` be a table without zero entry, `h` a
common order of the relative phases of both sides, and `c` a positive integer such that `c ρ²`
is an integer for every magnitude `ρ` of either side. Then some integer `k` with
`0 ≤ k ≤ ∑_{π ∈ 𝒫} (n(π) - 1)` gives admissible multiplicities `n_ρ = (c ρ²)^k` on both sides;
here `𝒫` is the set of the nonzero profiles of the twin classes of both sides at the degrees
`1 ≤ d ≤ h`, indexed by the magnitudes, and `n(π)` the number of nonzero components of `π`. -/
theorem exists_admissible_powerMultiplicity (B : Fin l → Fin r → ℂ) (hl : 0 < l) (hr : 0 < r)
    (live : ∀ x y, B x y ≠ 0) {h : ℕ} (hh : 0 < h) (ord : ∀ x, rowPhase B x ^ h = 1)
    (ord' : ∀ y, rowPhase (transposeTable B) y ^ h = 1) {c : ℕ} (hc : 0 < c)
    (hint : ∀ x, ∃ m : ℤ, (c : ℝ) * magnitude B x ^ 2 = m)
    (hint' : ∀ y, ∃ m : ℤ, (c : ℝ) * magnitude (transposeTable B) y ^ 2 = m) :
    ∃ k ≤ exponentBound B h,
      Admissible B (powerMultiplicity c k) ∧
        Admissible (transposeTable B) (powerMultiplicity c k) := by
  classical
  have live' : ∀ y x, transposeTable B y x ≠ 0 := fun y x => live x y
  -- every magnitude in a member of `𝒫` is positive with `c ρ²` an integer
  have hgood : ∀ π ∈ exponentProfiles B h, ∀ ρ ∈ π.support,
      0 < ρ ∧ ∃ m : ℤ, (c : ℝ) * ρ ^ 2 = m := by
    intro π hπ ρ hρ
    rcases mem_support_of_mem_exponentProfiles hπ hρ with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨magnitude_pos hl hr live x, hint x⟩
    · exact ⟨magnitude_pos hr hl live' y, hint' y⟩
  obtain ⟨k, hkN, hk⟩ := exists_good_exponent (exponentProfiles B h)
    (fun π hπ => (Finset.mem_filter.mp hπ).2) (fun ρ => ⌊(c : ℝ) * ρ ^ 2⌋₊)
    (fun π hπ ρ hρ => (floor_base_of_int hc (hgood π hπ ρ hρ).1 (hgood π hπ ρ hρ).2).2)
    (fun π hπ ρ hρ ρ' hρ' e => by
      have e1 := (floor_base_of_int hc (hgood π hπ ρ hρ).1 (hgood π hπ ρ hρ).2).1
      have e2 := (floor_base_of_int hc (hgood π hπ ρ' hρ').1 (hgood π hπ ρ' hρ').2).1
      have e' : (c : ℝ) * ρ ^ 2 = (c : ℝ) * ρ' ^ 2 := by
        rw [← e1, ← e2]
        exact congrArg (fun m : ℕ => (m : ℝ)) e
      have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
      exact (pow_left_inj₀ (hgood π hπ ρ hρ).1.le (hgood π hπ ρ' hρ').1.le two_ne_zero).mp
        (mul_left_cancel₀ hc' e'))
  refine ⟨k, hkN, ?_, ?_⟩
  · refine admissible_powerMultiplicity_of_good hl hr live hh ord hc hint _ ?_ k hk
    intro x d hd hne
    unfold exponentProfiles
    refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ ?_, hne⟩
    exact Finset.mem_image.mpr ⟨(d, x), Finset.mem_product.mpr ⟨hd, Finset.mem_univ _⟩, rfl⟩
  · refine admissible_powerMultiplicity_of_good hr hl live' hh ord' hc hint' _ ?_ k hk
    intro y d hd hne
    unfold exponentProfiles
    refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ ?_, hne⟩
    exact Finset.mem_image.mpr ⟨(d, y), Finset.mem_product.mpr ⟨hd, Finset.mem_univ _⟩, rfl⟩

end SymPlGH.Paper.Magnitudes

end
