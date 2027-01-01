module

public import SymPlGH.Paper.PrintedForms.PowerMultiplicities
/-!
# Admissible multiplicities with a bound: the degrees below a common order (Section 4.4)

Let a normal form, of a nonbipartite or of a bipartite block, have magnitudes whose squares are
positive rational numbers, let `c` be a positive integer such that every `c ρ_k²` is an integer,
and let `h` be a common order of the phases. Then some integer `ν` with
`0 ≤ ν ≤ ∑_{d=1}^{h-1} (n(π(d)) - 1)`, the sum being over the degrees from `1` to `h - 1` that
are not vanishing degrees, gives admissible multiplicities `n_k = (c ρ_k²)^ν`; for a bipartite
block `c` is taken for both sides, and the sum is over the degrees of each side.

At the degree `h` itself every phase is one, the sum `∑_k n_k θ^h` is a sum of positive integers,
and no exponent is excluded; the bad exponents come from the degrees below `h` only.

* `degreeBoundBelow`: the bound `∑_{d=1}^{h-1} (n(π(d)) - 1)` over the live degrees below `h`.
* `ProfileLaw.good_of_degrees_below`: a good exponent at the live degrees below `h` is good at
  every nonzero profile of the degrees `1` to `h`.
* `NormalForm.exists_admissible_powerMultiplicity_below`,
  `BipartiteNormalForm.exists_admissible_powerMultiplicity_below`: the bound as printed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper

open scoped BigOperators Classical

variable {K : Type} [Field K] [CharZero K]

section Degrees

variable {e m t : ℕ} {phase : (Fin e → Fin 2) → Fin m → Fin t → K} {magnitude : Fin t → K}

/-- The bound `∑_{d=1}^{h-1} (n(π(d)) - 1)` over the degrees `1 ≤ d ≤ h - 1` that are not
vanishing degrees, with `π(d)` the vector of the profile law at `d`. -/
def degreeBoundBelow (hP : ProfileLaw phase magnitude) (h : ℕ) : ℕ :=
  ∑ d ∈ (liveDegrees phase magnitude h).filter (· < h),
    (profileSupportCard magnitude (hP.vector d) - 1)

/-- **A good exponent at the live degrees below `h` is good at every nonzero profile** of a class
at the degrees `1` to `h`, for the multiplicities `n_k = base_k^ν` with positive integers
`base_k` depending on the magnitude only, when `h` is a common order of the phases. -/
theorem ProfileLaw.good_of_degrees_below (hP : ProfileLaw phase magnitude) (base : Fin t → ℕ)
    (hpos : ∀ k, 0 < base k) (hbase : ∀ k l, magnitude k = magnitude l → base k = base l)
    {h : ℕ} (hord : ∀ a k, phase 0 a k ^ h = 1) (ν : ℕ)
    (hdeg : ∀ d ∈ (liveDegrees phase magnitude h).filter (· < h),
      ∑ r ∈ magnitudeSet magnitude, hP.vector d r * (baseOf magnitude base r : K) ^ ν ≠ 0) :
    ∀ π ∈ nonzeroProfiles phase magnitude h,
      ∑ r ∈ magnitudeSet magnitude, π r * (baseOf magnitude base r : K) ^ ν ≠ 0 := by
  intro π hπ
  obtain ⟨hπ', hne⟩ := Finset.mem_filter.mp hπ
  obtain ⟨⟨d, a⟩, hda, rfl⟩ := Finset.mem_image.mp hπ'
  have hd1 := (Finset.mem_product.mp hda).1
  have hdh := (Finset.mem_Icc.mp hd1).2
  rcases lt_or_eq_of_le hdh with hlt | rfl
  · have hlive : d ∉ vanishingDegrees phase magnitude := fun hv => hne (hv a)
    have hε : hP.multiplier a d ≠ 0 := fun h0 => hne (by rw [hP.profile_eq, h0, zero_smul])
    rw [hP.profile_eq]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    exact mul_ne_zero hε (hdeg d (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hd1, hlive⟩, hlt⟩))
  · -- at the degree `h` every phase is one
    rw [← sum_pow_eq_profile phase magnitude base hbase ν a d]
    simp only [hord, mul_one]
    obtain ⟨k⟩ : Nonempty (Fin t) := by
      by_contra h0
      rw [not_nonempty_iff] at h0
      apply hne
      funext r
      simp [phaseProfile]
    have hk : (0 : ℕ) < ∑ l, base l ^ ν :=
      lt_of_lt_of_le (pow_pos (hpos k) ν)
        (Finset.single_le_sum (f := fun l => base l ^ ν) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ k))
    have : ((∑ l, base l ^ ν : ℕ) : K) ≠ 0 := by exact_mod_cast hk.ne'
    simpa [Nat.cast_sum] using this

end Degrees

namespace NormalForm

variable {X : Type} {A : X → X → K} (F : NormalForm A)

/-- **The second choice of admissible multiplicities, with the printed bound** (Section 4.4),
nonbipartite blocks. Let the squares of the magnitudes be positive rational numbers, let `c` be a
positive integer such that every `c ρ_k²` is an integer, and let `h` be a common order of the
phases. Then for some integer `ν` with `0 ≤ ν ≤ ∑_{d=1}^{h-1} (n(π(d)) - 1)`, the sum being over
the degrees from `1` to `h - 1` that are not vanishing degrees, the multiplicities
`n_k = (c ρ_k²)^ν` are admissible. -/
theorem exists_admissible_powerMultiplicity_below {c : ℕ} (hc : 0 < c)
    (hq : ∀ k, ∃ q : ℚ, 0 < q ∧ F.magnitude k ^ 2 = q)
    (hint : ∀ k, ∃ z : ℤ, (c : K) * F.magnitude k ^ 2 = z) {h : ℕ} (hh : 0 < h)
    (hord : ∀ a k, F.phase 0 a k ^ h = 1) :
    ∃ ν ≤ degreeBoundBelow F.profileLaw h, ∃ n : Fin F.twins → ℕ,
      (∀ k, (n k : K) = ((c : K) * F.magnitude k ^ 2) ^ ν) ∧ F.Admissible n := by
  have : NeZero F.twins := ⟨F.twins_pos.ne'⟩
  obtain ⟨base, hpos, hb⟩ := exists_base F.magnitude hc hq hint
  obtain ⟨hinj, hbase⟩ := base_injOn F.magnitude F.magnitude_reduced c hc base hb
  obtain ⟨ν, hν, hgood⟩ := exists_good_exponent_field
    ((liveDegrees F.phase F.magnitude h).filter (· < h))
    (fun _ => magnitudeSet F.magnitude) F.profileLaw.vector (fun _ => baseOf F.magnitude base)
    (fun d hd => F.profileLaw.exists_vector_ne_zero
      (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2)
    (fun _ _ r hr => by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hr
      rw [baseOf_magnitude F.magnitude base hbase]; exact hpos k)
    (fun _ _ => hinj)
  refine ⟨ν, hν, fun k => base k ^ ν, fun k => by push_cast; rw [hb], ?_⟩
  exact admissible_of_good F.phase F.magnitude base hpos hbase hh hord ν
    (F.profileLaw.good_of_degrees_below base hpos hbase hord ν hgood)

end NormalForm

namespace BipartiteNormalForm

variable {L R : Type} {B : L → R → K} (F : BipartiteNormalForm B)

/-- The printed bound for a bipartite block: the sum of `n(π(d)) - 1` over the live degrees
`1 ≤ d ≤ h - 1` of the rows, and of `n(π'(d)) - 1` over those of the columns. -/
def degreeBoundBelow (h : ℕ) : ℕ :=
  SymPlGH.Paper.degreeBoundBelow F.rowProfileLaw h +
    SymPlGH.Paper.degreeBoundBelow F.colProfileLaw h

/-- **The second choice of admissible multiplicities, with the printed bound** (Section 4.4),
bipartite blocks: `c` is taken for both sides, and `ν` is at most the sum, over the degrees
`1 ≤ d ≤ h - 1` of each side that are not vanishing degrees of that side, of `n(π(d)) - 1` with
the profiles `π(d)` and `π'(d)` of the two sides. -/
theorem exists_admissible_powerMultiplicity_below {c : ℕ} (hc : 0 < c)
    (hq : ∀ k, ∃ q : ℚ, 0 < q ∧ F.rowMagnitude k ^ 2 = q)
    (hq' : ∀ k, ∃ q : ℚ, 0 < q ∧ F.colMagnitude k ^ 2 = q)
    (hint : ∀ k, ∃ z : ℤ, (c : K) * F.rowMagnitude k ^ 2 = z)
    (hint' : ∀ k, ∃ z : ℤ, (c : K) * F.colMagnitude k ^ 2 = z) {h : ℕ} (hh : 0 < h)
    (hord : ∀ a k, F.rowPhase 0 a k ^ h = 1) (hord' : ∀ a k, F.colPhase 0 a k ^ h = 1) :
    ∃ ν ≤ F.degreeBoundBelow h, ∃ (n : Fin F.rowTwins → ℕ) (n' : Fin F.colTwins → ℕ),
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
    (((liveDegrees F.rowPhase F.rowMagnitude h).filter (· < h)).disjSum
      ((liveDegrees F.colPhase F.colMagnitude h).filter (· < h)))
    (Sum.elim (fun _ => magnitudeSet F.rowMagnitude) (fun _ => magnitudeSet F.colMagnitude))
    (Sum.elim F.rowProfileLaw.vector F.colProfileLaw.vector)
    (Sum.elim (fun _ => baseOf F.rowMagnitude base) (fun _ => baseOf F.colMagnitude base'))
    (by
      rintro (d | d) hd <;> simp only [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hd
      · exact F.rowProfileLaw.exists_vector_ne_zero
          (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2
      · exact F.colProfileLaw.exists_vector_ne_zero
          (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2)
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
  have hν' : ν ≤ F.degreeBoundBelow h := by
    refine hν.trans_eq ?_
    rw [Finset.sum_disjSum]
    rfl
  refine ⟨ν, hν', fun k => base k ^ ν, fun k => base' k ^ ν, fun k => by push_cast; rw [hb],
    fun k => by push_cast; rw [hb'], ?_, ?_⟩
  · exact admissible_of_good F.rowPhase F.rowMagnitude base hpos hbase hh hord ν
      (F.rowProfileLaw.good_of_degrees_below base hpos hbase hord ν fun d hd =>
        hgood (Sum.inl d) (Finset.inl_mem_disjSum.mpr hd))
  · exact admissible_of_good F.colPhase F.colMagnitude base' hpos' hbase' hh hord' ν
      (F.colProfileLaw.good_of_degrees_below base' hpos' hbase' hord' ν fun d hd =>
        hgood (Sum.inr d) (Finset.inr_mem_disjSum.mpr hd))

end BipartiteNormalForm

end SymPlGH.Paper
