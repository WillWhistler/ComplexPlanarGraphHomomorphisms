module

public import SymPlGH.Structure.Lift.Tests
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Group.TypeTags.Pointwise

/-!
# The profile law from root-of-unity ratios of the profile values

Theorem 20.2 and Lemma 20.1: the
largest-level argument. If the values `F_{i,n}(k) = ∑_l c_{i,n}(l) l^k`
of two classes have ratios in a fixed finite set of roots of unity for
every `k` at which both are nonzero, the coefficient vectors are
proportional by a root of unity.

* `eventually_levelSum_ne_zero`: a nonzero coefficient vector on finitely
  many positive levels gives a nonzero level sum for all large `k`.
* `profileLaw_of_uniformRatios`: the abstract law for a family of
  coefficient vectors.
* `rowProfileLaw_of_uniformRatios`: `RowProfileLaw` of a zero-free array
  with columns, from the ratio property of `rowProfileValue`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure

open Filter Topology
open scoped BigOperators

/-- Lemma 20.1: a nonzero coefficient vector on finitely many positive
levels has nonzero level sums for all large exponents (divide by the
largest level with nonzero coefficient). -/
theorem eventually_levelSum_ne_zero (S : Finset ℝ) (positive : ∀ L ∈ S, 0 < L)
    (a : ℝ → ℂ) (live : ∃ L ∈ S, a L ≠ 0) :
    ∀ᶠ k : ℕ in atTop, ∑ L ∈ S, a L * (L : ℂ) ^ k ≠ 0 := by
  classical
  let S' := S.filter (fun L => a L ≠ 0)
  have ne : S'.Nonempty := by
    obtain ⟨L, hL, h⟩ := live
    exact ⟨L, Finset.mem_filter.mpr ⟨hL, h⟩⟩
  let M := S'.max' ne
  have hMS' : M ∈ S' := Finset.max'_mem _ _
  have hMS : M ∈ S := (Finset.mem_filter.mp hMS').1
  have haM : a M ≠ 0 := (Finset.mem_filter.mp hMS').2
  have Mpos : 0 < M := positive M hMS
  let g (k : ℕ) : ℂ := ∑ L ∈ S, a L * (((L / M) ^ k : ℝ) : ℂ)
  have term (L : ℝ) (hL : L ∈ S) : Tendsto (fun k : ℕ => a L * (((L / M) ^ k : ℝ) : ℂ)) atTop
      (𝓝 (if L = M then a L else 0)) := by
    by_cases hLM : L = M
    · subst hLM
      simp only [div_self Mpos.ne', one_pow, Complex.ofReal_one, mul_one, ite_true]
      exact tendsto_const_nhds
    · simp only [hLM, ite_false]
      by_cases haL : a L = 0
      · simp only [haL, zero_mul]
        exact tendsto_const_nhds
      · have le : L ≤ M := Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hL, haL⟩)
        have lt : L < M := lt_of_le_of_ne le hLM
        have Lpos := positive L hL
        have ratio : Tendsto (fun k : ℕ => (L / M) ^ k) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg Lpos.le Mpos.le)
            ((div_lt_one Mpos).mpr lt)
        have cast := (Complex.continuous_ofReal.tendsto 0).comp ratio
        simp only [Complex.ofReal_zero] at cast
        simpa using cast.const_mul (a L)
  have limit : Tendsto g atTop (𝓝 (a M)) := by
    have sum := tendsto_finsetSum S term
    simp only [Finset.sum_ite_eq', hMS, ite_true] at sum
    exact sum
  have eventually : ∀ᶠ k in atTop, g k ≠ 0 := limit.eventually_ne haM
  filter_upwards [eventually] with k hk
  have expand : ∑ L ∈ S, a L * (L : ℂ) ^ k = (M : ℂ) ^ k * g k := by
    simp only [g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [Complex.ofReal_pow, Complex.ofReal_div, div_pow]
    have : (M : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast Mpos.ne')
    field_simp
  rw [expand]
  exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast Mpos.ne')) hk

/-- The abstract law of Theorem 20.2: coefficient vectors supported on
finitely many positive levels, whose level sums have ratios that are
`N`-th roots of unity whenever both are nonzero, are all zero or all
root-of-unity (or zero) multiples of one nonzero vector. -/
theorem profileLaw_of_uniformRatios {X : Type*} (S : Finset ℝ) (positive : ∀ L ∈ S, 0 < L)
    (c : X → ℝ → ℂ) (support : ∀ x L, L ∉ S → c x L = 0) (N : ℕ) (hN : 0 < N)
    (ratio : ∀ (k : ℕ), 0 < k → ∀ x x' : X, ∑ L ∈ S, c x L * (L : ℂ) ^ k ≠ 0 →
      ∑ L ∈ S, c x' L * (L : ℂ) ^ k ≠ 0 →
      ((∑ L ∈ S, c x L * (L : ℂ) ^ k) / ∑ L ∈ S, c x' L * (L : ℂ) ^ k) ^ N = 1) :
    (∀ x, c x = 0) ∨
      ∃ c₀ : ℝ → ℂ, c₀ ≠ 0 ∧ ∀ x, ∃ ω : ℂ, IsTorsionOrZero ω ∧ c x = ω • c₀ := by
  classical
  by_cases allZero : ∀ x, c x = 0
  · exact Or.inl allZero
  right
  push Not at allZero
  obtain ⟨x₀, hx₀⟩ := allZero
  have liveOf (x : X) (hx : c x ≠ 0) : ∃ L ∈ S, c x L ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext fun L => if hL : L ∈ S then h L hL else support x L hL)
  refine ⟨c x₀, hx₀, fun x => ?_⟩
  by_cases hx : c x = 0
  · exact ⟨0, Or.inl rfl, by rw [hx, zero_smul]⟩
  let F (y : X) (k : ℕ) : ℂ := ∑ L ∈ S, c y L * (L : ℂ) ^ k
  have both : ∀ᶠ k in atTop, F x k ≠ 0 ∧ F x₀ k ≠ 0 :=
    (eventually_levelSum_ne_zero S positive _ (liveOf x hx)).and
      (eventually_levelSum_ne_zero S positive _ (liveOf x₀ hx₀))
  let roots : Finset ℂ := Polynomial.nthRootsFinset N (1 : ℂ)
  have found : ∃ ω ∈ roots, ∃ᶠ k in atTop, F x k = ω * F x₀ k := by
    by_contra none
    push Not at none
    have avoid : ∀ᶠ k in atTop, ∀ ω ∈ roots, F x k ≠ ω * F x₀ k :=
      (Filter.eventually_all_finset roots).mpr fun ω hω => (none ω hω).mono fun _ h => h
    obtain ⟨k, ⟨hk, hk'⟩, kpos⟩ := ((both.and avoid).and (eventually_gt_atTop 0)).exists
    have mem : F x k / F x₀ k ∈ roots :=
      (Polynomial.mem_nthRootsFinset hN 1).mpr (ratio k kpos x x₀ hk.1 hk.2)
    exact hk' _ mem (by rw [div_mul_cancel₀ _ hk.2])
  obtain ⟨ω, hω, freq⟩ := found
  have rootω : ω ^ N = 1 := (Polynomial.mem_nthRootsFinset hN 1).mp hω
  refine ⟨ω, Or.inr ⟨N, hN, rootω⟩, ?_⟩
  let d (L : ℝ) : ℂ := c x L - ω * c x₀ L
  have dzero : ∀ L ∈ S, d L = 0 := by
    by_contra h
    push Not at h
    obtain ⟨L, hL, hd⟩ := h
    have ev := eventually_levelSum_ne_zero S positive d ⟨L, hL, hd⟩
    obtain ⟨k, hk, hk'⟩ := (freq.and_eventually ev).exists
    apply hk'
    simp only [d, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    exact sub_eq_zero.mpr hk
  funext L
  change c x L = ω * c x₀ L
  by_cases hL : L ∈ S
  · exact sub_eq_zero.mp (dzero L hL)
  · rw [support x L hL, support x₀ L hL, mul_zero]

variable {l r : ℕ}

/-- The level sum of a row profile is the profile value. -/
theorem rowProfileValue_eq_levelSum (A : Fin l → Fin r → ℂ) (x : Fin l) (n k : ℕ) :
    rowProfileValue A x n k =
      ∑ L ∈ Finset.univ.image (rowLevel A), rowProfile A x n L * (L : ℂ) ^ k := by
  classical
  unfold rowProfileValue rowProfile
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => ?_
  simp only [ite_mul, zero_mul]
  by_cases hx' : RowsProportional A x' x
  · simp only [hx', true_and, ite_true]
    rw [Finset.sum_ite_eq]
    simp
  · simp [hx']

/-- The row profile vanishes off the row levels. -/
theorem rowProfile_support (A : Fin l → Fin r → ℂ) (x : Fin l) (n : ℕ) (L : ℝ)
    (hL : L ∉ Finset.univ.image (rowLevel A)) : rowProfile A x n L = 0 := by
  classical
  unfold rowProfile
  refine Finset.sum_eq_zero fun x' _ => ite_eq_right_iff.mpr ?_
  rintro ⟨-, rfl⟩
  exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hL

/-- The row level of a zero-free matrix with a column is positive. -/
theorem rowLevel_pos {A : Fin l → Fin r → ℂ} (live : ∀ x y, A x y ≠ 0) (hr : 0 < r)
    (x : Fin l) : 0 < rowLevel A x :=
  Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨⟨0, hr⟩, Finset.mem_univ _, Complex.normSq_pos.mpr (live x _)⟩

/-- Theorem 20.2, the last step of the proof: `RowProfileLaw` from a
uniform root-of-unity bound on the ratios of the profile values at positive exponents. -/
theorem rowProfileLaw_of_uniformRatios {A : Fin l → Fin r → ℂ} (live : ∀ x y, A x y ≠ 0)
    (hr : 0 < r) (N : ℕ) (hN : 0 < N)
    (ratio : ∀ (n k : ℕ), 0 < k → ∀ x x' : Fin l, rowProfileValue A x n k ≠ 0 →
      rowProfileValue A x' n k ≠ 0 →
      (rowProfileValue A x n k / rowProfileValue A x' n k) ^ N = 1) :
    RowProfileLaw A := by
  classical
  intro n
  have law := profileLaw_of_uniformRatios (Finset.univ.image (rowLevel A))
    (fun L hL => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hL
      exact rowLevel_pos live hr x)
    (fun x => rowProfile A x n) (fun x L hL => rowProfile_support A x n L hL) N hN
    (fun k kpos x x' hx hx' => by
      rw [← rowProfileValue_eq_levelSum] at hx hx' ⊢
      rw [← rowProfileValue_eq_levelSum]
      exact ratio n k kpos x x' hx hx')
  exact law

end SymPlGH.Structure
