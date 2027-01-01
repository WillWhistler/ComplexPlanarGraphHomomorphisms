module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.Linarith
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Logic.Embedding.Set
public import Mathlib.Order.ConditionallyCompletePartialOrder.Indexed
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Ordered-field relaxation of a normalized equality LP

A coordinate box around any exact feasible point satisfies explicit
relaxed inequalities. The relaxation at zero tolerance is exactly the
original normalized nonnegative equality system. This supplies the
inner-box half of a full-dimensional LP feasibility reduction.
-/

@[expose] public section

namespace SymPlGH.Core

open Matrix
open scoped Classical BigOperators

variable {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]

/-- A row-scaled relaxation. A zero row has
zero scale and imposes its exact constant equation. -/
def normalizedEqualityRelaxed
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (b : Fin m → K) (ε : K) (y : Fin n → K) : Prop :=
  (∀ j, -ε ≤ y j) ∧
  (∀ row, |(A *ᵥ y) row - b row| ≤
    ε * ∑ j : Fin n, |A row j|) ∧
  |(∑ j : Fin n, y j) - 1| ≤ (n : K) * ε

/-- Enlarging the tolerance preserves every relaxed inequality. -/
theorem normalizedEqualityRelaxed_mono
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (b : Fin m → K) (ε δ : K) (y : Fin n → K)
    (hεδ : ε ≤ δ)
    (hy : normalizedEqualityRelaxed A b ε y) :
    normalizedEqualityRelaxed A b δ y := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    exact (neg_le_neg hεδ).trans (hy.1 j)
  · intro row
    exact (hy.2.1 row).trans
      (mul_le_mul_of_nonneg_right hεδ
        (Finset.sum_nonneg fun j _ => abs_nonneg _))
  · exact hy.2.2.trans
      (mul_le_mul_of_nonneg_left hεδ
        (Nat.cast_nonneg n))

/-- At zero tolerance the relaxed predicate is exact normalized
feasibility. -/
theorem normalizedEqualityRelaxed_zero_iff
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (b : Fin m → K) (y : Fin n → K) :
    normalizedEqualityRelaxed A b 0 y ↔
      (∀ j, 0 ≤ y j) ∧ A *ᵥ y = b ∧
        (∑ j : Fin n, y j) = 1 := by
  constructor
  · rintro ⟨hnonnegative, hrows, hmass⟩
    refine ⟨by simpa using hnonnegative, ?_, ?_⟩
    · funext row
      have h := hrows row
      have hz : |(A *ᵥ y) row - b row| = 0 := by
        have hnonneg : 0 ≤ |(A *ᵥ y) row - b row| :=
          abs_nonneg _
        simp only [zero_mul] at h
        exact le_antisymm h hnonneg
      exact sub_eq_zero.mp (abs_eq_zero.mp hz)
    · have hz : |(∑ j : Fin n, y j) - 1| = 0 := by
        have hnonneg : 0 ≤ |(∑ j : Fin n, y j) - 1| :=
          abs_nonneg _
        simp only [mul_zero] at hmass
        exact le_antisymm hmass hnonneg
      exact sub_eq_zero.mp (abs_eq_zero.mp hz)
  · rintro ⟨hnonnegative, hrows, hmass⟩
    refine ⟨by simpa using hnonnegative, ?_, ?_⟩
    · intro row
      rw [congrFun hrows row]
      simp
    · rw [hmass]
      simp

/-- Every coordinate box of radius `ε` around a feasible point lies
in the row-scaled relaxed LP. -/
theorem normalizedEqualityRelaxed_of_close_feasible
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (b : Fin m → K) (ε : K)
    (x y : Fin n → K)
    (hx : ∀ j, 0 ≤ x j)
    (hsolve : A *ᵥ x = b)
    (hmass : (∑ j : Fin n, x j) = 1)
    (hclose : ∀ j, |y j - x j| ≤ ε) :
    normalizedEqualityRelaxed A b ε y := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    have hlow := (abs_le.mp (hclose j)).1
    linarith [hx j]
  · intro row
    have hrow := congrFun hsolve row
    change (∑ j : Fin n, A row j * x j) = b row at hrow
    have hdiff :
        (A *ᵥ y) row - b row =
          ∑ j : Fin n, A row j * (y j - x j) := by
      change (∑ j : Fin n, A row j * y j) - b row = _
      rw [← hrow, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hdiff]
    calc
      |∑ j : Fin n, A row j * (y j - x j)| ≤
          ∑ j : Fin n, |A row j * (y j - x j)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, |A row j| * |y j - x j| := by
        simp only [abs_mul]
      _ ≤ ∑ j : Fin n, |A row j| * ε := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left
          (hclose j) (abs_nonneg _)
      _ = ε * ∑ j : Fin n, |A row j| := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
  · have hdiff :
        (∑ j : Fin n, y j) - 1 =
          ∑ j : Fin n, (y j - x j) := by
      rw [← hmass, Finset.sum_sub_distrib]
    rw [hdiff]
    calc
      |∑ j : Fin n, (y j - x j)| ≤
          ∑ j : Fin n, |y j - x j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, ε := by
        apply Finset.sum_le_sum
        intro j _
        exact hclose j
      _ = (n : K) * ε := by simp

/-- A coordinate perturbation of a relaxed point increases the
row-scaled tolerance by at most the perturbation radius. -/
theorem normalizedEqualityRelaxed_of_close_relaxed
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (b : Fin m → K) (ε η : K)
    (y z : Fin n → K)
    (hy : normalizedEqualityRelaxed A b ε y)
    (hclose : ∀ j, |z j - y j| ≤ η) :
    normalizedEqualityRelaxed A b (ε + η) z := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    have hlow := (abs_le.mp (hclose j)).1
    linarith [hy.1 j]
  · intro row
    have hdiff :
        (A *ᵥ z) row - b row =
          ((A *ᵥ y) row - b row) +
            ∑ j : Fin n, A row j * (z j - y j) := by
      change (∑ j : Fin n, A row j * z j) - b row =
        ((∑ j : Fin n, A row j * y j) - b row) + _
      have hsum :
          (∑ j : Fin n, A row j * z j) =
            (∑ j : Fin n, A row j * y j) +
              ∑ j : Fin n, A row j * (z j - y j) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hsum]
      ring
    have hchange :
        |∑ j : Fin n, A row j * (z j - y j)| ≤
          η * ∑ j : Fin n, |A row j| := by
      calc
        _ ≤ ∑ j : Fin n, |A row j * (z j - y j)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin n, |A row j| * |z j - y j| := by
          simp only [abs_mul]
        _ ≤ ∑ j : Fin n, |A row j| * η := by
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_left
            (hclose j) (abs_nonneg _)
        _ = η * ∑ j : Fin n, |A row j| := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
    rw [hdiff]
    calc
      _ ≤ |(A *ᵥ y) row - b row| +
          |∑ j : Fin n, A row j * (z j - y j)| :=
        abs_add_le _ _
      _ ≤ ε * ∑ j : Fin n, |A row j| +
          η * ∑ j : Fin n, |A row j| :=
        add_le_add (hy.2.1 row) hchange
      _ = (ε + η) * ∑ j : Fin n, |A row j| := by ring
  · have hdiff :
        (∑ j : Fin n, z j) - 1 =
          ((∑ j : Fin n, y j) - 1) +
            ∑ j : Fin n, (z j - y j) := by
      rw [Finset.sum_sub_distrib]
      ring
    have hchange :
        |∑ j : Fin n, (z j - y j)| ≤
          (n : K) * η := by
      calc
        _ ≤ ∑ j : Fin n, |z j - y j| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin n, η := by
          apply Finset.sum_le_sum
          intro j _
          exact hclose j
        _ = (n : K) * η := by simp
    rw [hdiff]
    calc
      _ ≤ |(∑ j : Fin n, y j) - 1| +
          |∑ j : Fin n, (z j - y j)| :=
        abs_add_le _ _
      _ ≤ (n : K) * ε + (n : K) * η :=
        add_le_add hy.2.2 hchange
      _ = (n : K) * (ε + η) := by ring

/-- The relaxed mass and coordinate lower bounds also give a simple
outer coordinate bound. -/
theorem normalizedEqualityRelaxed_coordinate_le
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (b : Fin m → K) (ε : K)
    (hε : 0 ≤ ε) (y : Fin n → K)
    (hy : normalizedEqualityRelaxed A b ε y)
    (j : Fin n) :
    y j ≤ 1 + 2 * (n : K) * ε := by
  have hshift : y j + ε ≤
      ∑ k : Fin n, (y k + ε) := by
    apply Finset.single_le_sum
      (s := (Finset.univ : Finset (Fin n)))
      (f := fun k => y k + ε)
    · intro k _
      linarith [hy.1 k]
    · exact Finset.mem_univ j
  have hsumShift :
      (∑ k : Fin n, (y k + ε)) =
        (∑ k : Fin n, y k) + (n : K) * ε := by
    simp [Finset.sum_add_distrib]
  have hsumUpper :
      (∑ k : Fin n, y k) - 1 ≤ (n : K) * ε :=
    (le_abs_self _).trans hy.2.2
  rw [hsumShift] at hshift
  linarith

/-- With no variables, the relaxed unit-mass requirement is
inconsistent at every tolerance. -/
theorem normalizedEqualityRelaxed_noCoordinates
    {m : ℕ} (A : Matrix (Fin m) (Fin 0) K)
    (b : Fin m → K) (ε : K) (y : Fin 0 → K) :
    ¬ normalizedEqualityRelaxed A b ε y := by
  intro hy
  have hmass := hy.2.2
  simp at hmass
  linarith

/-- A zero coefficient row with a nonzero right-hand side makes
every row-scaled relaxation empty. -/
theorem normalizedEqualityRelaxed_inconsistentZeroRow
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (b : Fin m → K) (ε : K)
    (row : Fin m) (hzero : ∀ j, A row j = 0)
    (hb : b row ≠ 0) (y : Fin n → K) :
    ¬ normalizedEqualityRelaxed A b ε y := by
  intro hy
  have hrow := hy.2.1 row
  have hvalue : (A *ᵥ y) row = 0 := by
    change (∑ j : Fin n, A row j * y j) = 0
    simp [hzero]
  have habs : (∑ j : Fin n, |A row j|) = 0 := by
    simp [hzero]
  rw [hvalue, habs] at hrow
  simp only [zero_sub, abs_neg, mul_zero] at hrow
  have hz : |b row| = 0 := by
    have hnonnegative := abs_nonneg (b row)
    exact le_antisymm hrow hnonnegative
  exact hb (abs_eq_zero.mp hz)

end SymPlGH.Core
