module

public import SymPlGH.Core.Rational.RationalNormalizedSupportReduction
public import SymPlGH.Core.IntegerMatrixDeterminantBitBound
public import SymPlGH.Core.Rational.RationalAugmentedGlobalDenominator
public import SymPlGH.Complexity.Structured.RationalDivisionSize
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import SymPlGH.Core.Rational.RationalAugmentedMinorBitBound
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Tactic.Linarith
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import SymPlGH.Core.Rational.RationalNormalizedCostBasicPoint

/-!
# Phase-I normalized rational equality system

The phase-I variables contain half of a probability vector, positive
and negative row-residual variables, and one spare mass variable. A
positive row magnifier converts residual mass into exact row
equalities. Zero violation cost is equivalent to feasibility of the
original normalized rational system.
-/

@[expose] public section

namespace SymPlGH.Core

open Matrix
open scoped Classical BigOperators

/-- The four blocks of variables in the phase-I system. -/
structure RationalPhaseIPoint (m n : ℕ) where
  base : Fin n → ℚ
  positive : Fin m → ℚ
  negative : Fin m → ℚ
  spare : ℚ

/-- Total positive and negative row-residual mass. -/
def rationalPhaseICost
    {m n : ℕ} (p : RationalPhaseIPoint m n) : ℚ :=
  ∑ row : Fin m, (p.positive row + p.negative row)

/-- The exact phase-I equalities and coordinate inequalities. The
last equation is the unit normalization row. -/
def rationalPhaseIFeasible
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (M : ℚ)
    (p : RationalPhaseIPoint m n) : Prop :=
  (∀ j, 0 ≤ p.base j) ∧
  (∀ row, 0 ≤ p.positive row) ∧
  (∀ row, 0 ≤ p.negative row) ∧
  0 ≤ p.spare ∧
  (∑ j : Fin n, p.base j) = 1 / 2 ∧
  (∀ row : Fin m,
    2 * (∑ j : Fin n, A row j * p.base j) +
      M * (p.positive row - p.negative row) = b row) ∧
  (∑ j : Fin n, p.base j) +
      rationalPhaseICost p + p.spare = 1

/-- The phase one cost of a nonnegative point is nonnegative. -/
theorem rationalPhaseICost_nonneg
    {m n : ℕ} (p : RationalPhaseIPoint m n)
    (hpos : ∀ row, 0 ≤ p.positive row)
    (hneg : ∀ row, 0 ≤ p.negative row) :
    0 ≤ rationalPhaseICost p := by
  unfold rationalPhaseICost
  exact Finset.sum_nonneg fun row _ =>
    add_nonneg (hpos row) (hneg row)
/-- A phase I point of zero cost has zero artificial components. -/
theorem rationalPhaseICost_zero_components
    {m n : ℕ} (p : RationalPhaseIPoint m n)
    (hpos : ∀ row, 0 ≤ p.positive row)
    (hneg : ∀ row, 0 ≤ p.negative row)
    (hcost : rationalPhaseICost p = 0) :
    (∀ row, p.positive row = 0) ∧
      (∀ row, p.negative row = 0) := by
  have hall :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (s := (Finset.univ : Finset (Fin m)))
      (f := fun row => p.positive row + p.negative row)
      (by intro row _; exact add_nonneg (hpos row) (hneg row))).mp
        hcost
  constructor
  · intro row
    have h := hall row (Finset.mem_univ row)
    linarith [hpos row, hneg row]
  · intro row
    have h := hall row (Finset.mem_univ row)
    linarith [hpos row, hneg row]


/-- A zero-cost phase-I point gives an exact normalized rational
solution by doubling its base coordinates. -/
theorem rationalPhaseI_zeroCost_to_normalized
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (M : ℚ)
    (p : RationalPhaseIPoint m n)
    (hp : rationalPhaseIFeasible A b M p)
    (hcost : rationalPhaseICost p = 0) :
    (∀ j, 0 ≤ 2 * p.base j) ∧
      A *ᵥ (fun j => 2 * p.base j) = b ∧
      (∑ j : Fin n, 2 * p.base j) = 1 := by
  obtain ⟨hbase, hpos, hneg, _, hhalf, hrow, _⟩ := hp
  obtain ⟨hpositiveZero, hnegativeZero⟩ :=
    rationalPhaseICost_zero_components p hpos hneg hcost
  refine ⟨fun j => mul_nonneg (by norm_num) (hbase j), ?_, ?_⟩
  · funext row
    have hr := hrow row
    rw [hpositiveZero row, hnegativeZero row] at hr
    change (∑ j : Fin n, A row j * (2 * p.base j)) = b row
    calc
      _ = 2 * (∑ j : Fin n, A row j * p.base j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = b row := by linarith
  · calc
      (∑ j : Fin n, 2 * p.base j) =
          2 * (∑ j : Fin n, p.base j) := by
        rw [Finset.mul_sum]
      _ = 1 := by rw [hhalf]; ring

/-- An exact normalized rational solution gives a zero-cost phase-I
point, for any row magnifier. -/
theorem rationalPhaseI_of_normalized
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (M : ℚ)
    (x : Fin n → ℚ)
    (hx : ∀ j, 0 ≤ x j)
    (hsolve : A *ᵥ x = b)
    (hmass : (∑ j : Fin n, x j) = 1) :
    ∃ p : RationalPhaseIPoint m n,
      rationalPhaseIFeasible A b M p ∧
        rationalPhaseICost p = 0 := by
  let p : RationalPhaseIPoint m n :=
    ⟨fun j => x j / 2, fun _ => 0, fun _ => 0, 1 / 2⟩
  have hhalf : (∑ j : Fin n, p.base j) = 1 / 2 := by
    simp only [p]
    rw [← Finset.sum_div, hmass]
  have hcost : rationalPhaseICost p = 0 := by
    simp [rationalPhaseICost, p]
  refine ⟨p, ?_, hcost⟩
  refine ⟨fun j => div_nonneg (hx j) (by norm_num),
    by simp [p], by simp [p], by norm_num [p],
    hhalf, ?_, ?_⟩
  · intro row
    have hr := congrFun hsolve row
    change (∑ j : Fin n, A row j * x j) = b row at hr
    simp only [p, sub_self, mul_zero, add_zero]
    calc
      2 * (∑ j : Fin n, A row j * (x j / 2)) =
          ∑ j : Fin n, A row j * x j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = b row := hr
  · rw [hhalf, hcost]
    norm_num [p]

/-- Zero phase-I cost is equivalent to feasibility of the original
normalized rational system. -/
theorem rationalPhaseI_zeroCost_iff_normalized
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (M : ℚ) :
    (∃ p : RationalPhaseIPoint m n,
      rationalPhaseIFeasible A b M p ∧
        rationalPhaseICost p = 0) ↔
    (∃ x : Fin n → ℚ,
      (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b ∧
        (∑ j : Fin n, x j) = 1) := by
  constructor
  · rintro ⟨p, hp, hzero⟩
    exact ⟨fun j => 2 * p.base j,
      rationalPhaseI_zeroCost_to_normalized A b M p hp hzero⟩
  · rintro ⟨x, hx, hsolve, hmass⟩
    exact rationalPhaseI_of_normalized A b M x hx hsolve hmass

/-- A probability vector whose total row residual fits the phase-I
error budget gives a phase-I feasible point. Its cost is exactly the
residual mass divided by the magnifier. -/
theorem rationalPhaseI_of_boundedResidual
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (M : ℚ)
    (hM : 0 < M)
    (x : Fin n → ℚ)
    (hx : ∀ j, 0 ≤ x j)
    (hmass : (∑ j : Fin n, x j) = 1)
    (hbudget :
      (∑ row : Fin m, |b row - (A *ᵥ x) row|) / M ≤
        1 / 2) :
    ∃ p : RationalPhaseIPoint m n,
      rationalPhaseIFeasible A b M p ∧
        rationalPhaseICost p =
          (∑ row : Fin m, |b row - (A *ᵥ x) row|) / M := by
  let error : Fin m → ℚ :=
    fun row => b row - (A *ᵥ x) row
  let p : RationalPhaseIPoint m n := {
    base := fun j => x j / 2
    positive := fun row => (error row)⁺ / M
    negative := fun row => (error row)⁻ / M
    spare := 1 / 2 -
      (∑ row : Fin m, |error row|) / M
  }
  have hhalf : (∑ j : Fin n, p.base j) = 1 / 2 := by
    simp only [p]
    rw [← Finset.sum_div, hmass]
  have hcost :
      rationalPhaseICost p =
        (∑ row : Fin m, |error row|) / M := by
    unfold rationalPhaseICost
    change (∑ r : Fin m,
      ((error r)⁺ / M + (error r)⁻ / M)) = _
    calc
      _ = ∑ r : Fin m, |error r| / M := by
        apply Finset.sum_congr rfl
        intro r _
        rw [← add_div, posPart_add_negPart]
      _ = (∑ row : Fin m, |error row|) / M := by
        rw [Finset.sum_div]
  refine ⟨p, ?_, by simpa only [error] using hcost⟩
  refine ⟨fun j => div_nonneg (hx j) (by norm_num),
    fun row => div_nonneg (posPart_nonneg _) hM.le,
    fun row => div_nonneg (negPart_nonneg _) hM.le,
    ?_, hhalf, ?_, ?_⟩
  · change 0 ≤ 1 / 2 -
      (∑ row : Fin m, |error row|) / M
    change (∑ row : Fin m, |error row|) / M ≤
      1 / 2 at hbudget
    linarith
  · intro row
    have hr : (error row)⁺ - (error row)⁻ =
        error row := posPart_sub_negPart _
    have hcancel :
        M * ((error row)⁺ / M - (error row)⁻ / M) =
          error row := by
      rw [← sub_div, mul_div_cancel₀ _ hM.ne']
      exact hr
    change 2 * (∑ j : Fin n, A row j * (x j / 2)) +
      M * ((error row)⁺ / M - (error row)⁻ / M) = b row
    rw [hcancel]
    have hsum :
        2 * (∑ j : Fin n, A row j * (x j / 2)) =
          (A *ᵥ x) row := by
      change _ = ∑ j : Fin n, A row j * x j
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsum]
    dsimp [error]
    ring
  · rw [hhalf, hcost]
    change (1 / 2 : ℚ) +
      (∑ row : Fin m, |error row|) / M +
        (1 / 2 -
          (∑ row : Fin m, |error row|) / M) = 1
    ring

/-- A row budget containing both coefficient mass and the
dimension-weighted right-hand-side mass. -/
def rationalPhaseIRowBudget
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) : ℚ :=
  ∑ row : Fin m,
    ((∑ j : Fin n, |A row j|) + (n : ℚ) * |b row|)

/-- The phase one row budget is nonnegative. -/
theorem rationalPhaseIRowBudget_nonneg
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    0 ≤ rationalPhaseIRowBudget A b := by
  unfold rationalPhaseIRowBudget
  apply Finset.sum_nonneg
  intro row _
  exact add_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))

/-- The concrete positive magnifier used by the phase-I system. -/
def rationalPhaseIMagnifier
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) : ℚ :=
  4 * (rationalPhaseIRowBudget A b + 1)
/-- The phase one magnifier is positive. -/
theorem rationalPhaseIMagnifier_pos
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    0 < rationalPhaseIMagnifier A b := by
  unfold rationalPhaseIMagnifier
  nlinarith [rationalPhaseIRowBudget_nonneg A b]

/-- Any probability vector whose total residual is at most the row
budget gives a phase-I feasible point for the concrete magnifier. -/
theorem rationalPhaseI_of_residual_le_budget
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (x : Fin n → ℚ)
    (hx : ∀ j, 0 ≤ x j)
    (hmass : (∑ j : Fin n, x j) = 1)
    (hresidual :
      (∑ row : Fin m, |b row - (A *ᵥ x) row|) ≤
        rationalPhaseIRowBudget A b) :
    ∃ p : RationalPhaseIPoint m n,
      rationalPhaseIFeasible A b
        (rationalPhaseIMagnifier A b) p ∧
      rationalPhaseICost p =
        (∑ row : Fin m, |b row - (A *ᵥ x) row|) /
          rationalPhaseIMagnifier A b := by
  have hM := rationalPhaseIMagnifier_pos A b
  have hbudget :
      (∑ row : Fin m, |b row - (A *ᵥ x) row|) /
          rationalPhaseIMagnifier A b ≤ 1 / 2 := by
    apply (div_le_iff₀ hM).mpr
    unfold rationalPhaseIMagnifier
    nlinarith [rationalPhaseIRowBudget_nonneg A b]
  exact rationalPhaseI_of_boundedResidual
    A b (rationalPhaseIMagnifier A b)
      hM x hx hmass hbudget


/-- With at least one base coordinate, the concrete phase-I system
is nonempty for every rational matrix and right-hand side. -/
theorem rationalPhaseI_nonempty
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (hn : 0 < n) :
    ∃ p : RationalPhaseIPoint m n,
      rationalPhaseIFeasible A b
        (rationalPhaseIMagnifier A b) p := by
  let chosen : Fin n := ⟨0, hn⟩
  let x : Fin n → ℚ := fun j => if j = chosen then 1 else 0
  have hx : ∀ j, 0 ≤ x j := by
    intro j
    by_cases hj : j = chosen <;> simp [x, hj]
  have hmass : (∑ j : Fin n, x j) = 1 := by
    simp [x]
  have hAx (row : Fin m) : (A *ᵥ x) row = A row chosen := by
    change (∑ j : Fin n, A row j * x j) = _
    simp [x]
  have hresidual :
      (∑ row : Fin m, |b row - (A *ᵥ x) row|) ≤
        rationalPhaseIRowBudget A b := by
    unfold rationalPhaseIRowBudget
    apply Finset.sum_le_sum
    intro row _
    rw [hAx]
    have hcoeff :
        |A row chosen| ≤ ∑ j : Fin n, |A row j| := by
      apply Finset.single_le_sum
        (s := (Finset.univ : Finset (Fin n)))
        (f := fun j => |A row j|)
      · intro j _
        exact abs_nonneg _
      · exact Finset.mem_univ chosen
    have hnCast : (1 : ℚ) ≤ n := by
      exact_mod_cast hn
    have hb : |b row| ≤ (n : ℚ) * |b row| := by
      nlinarith [abs_nonneg (b row)]
    have htriangle :
        |b row - A row chosen| ≤
          |b row| + |A row chosen| := by
      have h := abs_add_le (b row) (-A row chosen)
      simpa only [sub_eq_add_neg, abs_neg] using h
    linarith
  obtain ⟨p, hp, _⟩ :=
    rationalPhaseI_of_residual_le_budget
      A b x hx hmass hresidual
  exact ⟨p, hp⟩

end SymPlGH.Core
