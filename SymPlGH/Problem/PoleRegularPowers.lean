module

public import SymPlGH.Problem.NeutralLevelProjector
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Order.Filter.Finite

/-!
# Regular powers of a weighted column Gram

For each pair of columns, the coefficient at one positive weight
level is their inner product on that level. The largest level
with a nonzero coefficient dominates all lower levels at large
powers. Finiteness makes the support test simultaneous.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Filter
open scoped Matrix Topology

private theorem eventually_sum_pow_mul_ne_zero_iff
    (levels : Finset ℝ) (coef : ℝ → ℂ)
    (positive : ∀ l ∈ levels, 0 < l) :
    ∀ᶠ k : ℕ in atTop,
      (∑ l ∈ levels, (l : ℂ) ^ k * coef l) ≠ 0 ↔ ∃ l ∈ levels, coef l ≠ 0 := by
  classical
  let active := levels.filter (fun l => coef l ≠ 0)
  have restricted (k : ℕ) :
      (∑ l ∈ levels, (l : ℂ) ^ k * coef l) =
        ∑ l ∈ active, (l : ℂ) ^ k * coef l := by
    symm
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro l hl outside
    have hz : coef l = 0 := by
      by_contra nonzero
      exact outside (Finset.mem_filter.mpr ⟨hl, nonzero⟩)
    rw [hz, mul_zero]
  by_cases someActive : active.Nonempty
  · let max := active.max' someActive
    have maxActive : max ∈ active := Finset.max'_mem _ _
    have maxSource := Finset.mem_filter.mp maxActive
    have maxPositive := positive max maxSource.1
    let term (l : ℝ) (k : ℕ) : ℂ := (((l / max : ℝ) : ℂ) ^ k) * coef l
    have tendstoTerm (l : ℝ) (member : l ∈ active) :
        Tendsto (term l) atTop (𝓝 (if l = max then coef l else 0)) := by
      by_cases eq : l = max
      · subst l
        simp [term, maxPositive.ne']
      · have below : l < max :=
          (Finset.le_max' active l member).lt_of_ne eq
        have nonneg := (positive l (Finset.mem_filter.mp member).1).le
        have small : ‖((l / max : ℝ) : ℂ)‖ < 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg nonneg maxPositive.le)]
          exact (div_lt_one maxPositive).mpr below
        simpa only [term, ite_eq_right eq, zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_norm_lt_one small).mul_const (coef l)
    have sums : Tendsto (fun k : ℕ => ∑ l ∈ active, term l k) atTop (𝓝 (coef max)) := by
      simpa only [Finset.sum_ite_eq', ite_eq_left maxActive] using
        (tendsto_finsetSum active tendstoTerm)
    have eventuallyNonzero : ∀ᶠ k : ℕ in atTop, (∑ l ∈ active, term l k) ≠ 0 := by
      have neighborhood : ∀ᶠ z : ℂ in 𝓝 (coef max), z ≠ 0 :=
        isOpen_compl_singleton.mem_nhds maxSource.2
      exact sums.eventually neighborhood
    have formula (k : ℕ) :
        ∑ l ∈ active, (l : ℂ) ^ k * coef l =
          (max : ℂ) ^ k * ∑ l ∈ active, term l k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      have factor : (max : ℂ) * ((l / max : ℝ) : ℂ) = (l : ℂ) := by
        rw [← Complex.ofReal_mul]
        congr 1
        field_simp
      change (l : ℂ) ^ k * coef l =
        (max : ℂ) ^ k * ((((l / max : ℝ) : ℂ) ^ k) * coef l)
      rw [← mul_assoc, ← mul_pow, factor]
    filter_upwards [eventuallyNonzero] with k nonzero
    rw [restricted, formula]
    refine ⟨fun _ => ⟨max, maxSource.1, maxSource.2⟩, fun _ => ?_⟩
    exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr maxPositive.ne')) nonzero
  · have empty : active = ∅ := Finset.not_nonempty_iff_eq_empty.mp someActive
    filter_upwards [] with k
    rw [restricted, empty, Finset.sum_empty]
    refine ⟨fun h => (h rfl).elim, ?_⟩
    rintro ⟨l, member, nonzero⟩
    exact (someActive ⟨l, Finset.mem_filter.mpr ⟨member, nonzero⟩⟩).elim

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The weighted Gram of the columns at one power of the unary. -/
def polePowerGram (A : Matrix X Y ℂ) (w : X → ℝ) (k : ℕ) : Matrix Y Y ℂ :=
  fun a b => ∑ x, (w x : ℂ) ^ k * (star (A x a) * A x b)

/-- Its coefficient on one exact weight level. -/
def poleLevelGram (A : Matrix X Y ℂ) (w : X → ℝ) (level : ℝ) : Matrix Y Y ℂ := by
  classical
  exact fun a b => ∑ x ∈ Finset.univ.filter (fun x => w x = level),
    star (A x a) * A x b

omit [Fintype Y] in
/-- The `k`-th pole power Gram matrix is the sum over weight levels of the level to the `k`-th
    power times the level Gram matrix. -/
theorem polePowerGram_eq_level_sum
    (A : Matrix X Y ℂ) (w : X → ℝ) (k : ℕ) (a b : Y) :
    polePowerGram A w k a b =
      ∑ l ∈ Finset.univ.image w, (l : ℂ) ^ k * poleLevelGram A w l a b := by
  classical
  unfold polePowerGram poleLevelGram
  have maps (x : X) (_ : x ∈ Finset.univ) : w x ∈ Finset.univ.image w :=
    Finset.mem_image_of_mem _ (Finset.mem_univ x)
  rw [← Finset.sum_fiberwise_of_maps_to maps (fun x => (w x : ℂ) ^ k * (star (A x a) * A x b))]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [(Finset.mem_filter.mp hx).2]

omit [Fintype Y] in
/-- The level Gram at a value that is not one of the weights vanishes. -/
theorem poleLevelGram_eq_zero_of_not_level
    (A : Matrix X Y ℂ) (w : X → ℝ) {l : ℝ}
    (outside : l ∉ Finset.univ.image w) (a b : Y) :
    poleLevelGram A w l a b = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro x hx
  exact (outside ((Finset.mem_filter.mp hx).2 ▸ Finset.mem_image_of_mem w
    (Finset.mem_univ x))).elim

/-- At a regular power, a column pair is live exactly when it has a
nonzero inner product at some weight level. -/
def IsRegularPolePower (A : Matrix X Y ℂ) (w : X → ℝ) (k : ℕ) : Prop :=
  ∀ a b, polePowerGram A w k a b ≠ 0 ↔ ∃ l : ℝ, poleLevelGram A w l a b ≠ 0

/-- All sufficiently large powers are regular simultaneously. -/
theorem eventually_isRegularPolePower (A : Matrix X Y ℂ) (w : X → ℝ)
    (positive : ∀ x, 0 < w x) :
    ∀ᶠ k : ℕ in atTop, IsRegularPolePower A w k := by
  classical
  apply Filter.eventually_all.mpr
  intro a
  apply Filter.eventually_all.mpr
  intro b
  have weightsPositive (l : ℝ) (member : l ∈ Finset.univ.image w) : 0 < l := by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp member
    exact positive x
  filter_upwards [eventually_sum_pow_mul_ne_zero_iff
    (Finset.univ.image w) (fun l => poleLevelGram A w l a b) weightsPositive] with k reg
  rw [polePowerGram_eq_level_sum]
  refine reg.trans ⟨?_, ?_⟩
  · rintro ⟨l, _, live⟩
    exact ⟨l, live⟩
  · rintro ⟨l, live⟩
    refine ⟨l, ?_, live⟩
    by_contra missing
    exact live (poleLevelGram_eq_zero_of_not_level A w missing a b)

/-- For positive weights some positive power is a regular pole power. -/
theorem exists_isRegularPolePower (A : Matrix X Y ℂ) (w : X → ℝ)
    (positive : ∀ x, 0 < w x) :
    ∃ k : ℕ, 0 < k ∧ IsRegularPolePower A w k :=
  ((eventually_gt_atTop (0 : ℕ)).and (eventually_isRegularPolePower A w positive)).exists

end SymPlGH.TwoSorted
