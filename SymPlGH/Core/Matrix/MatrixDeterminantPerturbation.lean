module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# Determinant bounds under coordinate rounding

A finite product changes by a controlled amount when each factor is
rounded. Applying this to the Leibniz expansion gives an entrywise
determinant error bound.
-/

@[expose] public section

namespace SymPlGH.Core

open Matrix
open scoped Classical BigOperators

private theorem finset_abs_prod_le_pow
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (values : ι → ℝ)
    (bound : ℝ)
    (hbound : ∀ index ∈ s,
      |values index| ≤ bound) :
    |∏ index ∈ s, values index| ≤
      bound ^ s.card := by
  calc
    |∏ index ∈ s, values index| =
        ∏ index ∈ s, |values index| :=
      Finset.abs_prod s values
    _ ≤ ∏ _index ∈ s, bound :=
      Finset.prod_le_prod₀
        (by intro index membership; positivity)
        (by intro index membership;
            exact hbound index membership)
    _ = bound ^ s.card := by simp

/-- If corresponding factors differ by at most `delta` and every
factor is bounded by `bound ≥ 1`, their products differ by at most
`card · delta · bound^card`. -/
theorem finset_abs_prod_sub_prod_le
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (first second : ι → ℝ)
    (bound delta : ℝ)
    (hbound : 1 ≤ bound)
    (hdelta : 0 ≤ delta)
    (hfirst : ∀ index ∈ s,
      |first index| ≤ bound)
    (hsecond : ∀ index ∈ s,
      |second index| ≤ bound)
    (hdiff : ∀ index ∈ s,
      |first index - second index| ≤ delta) :
    |(∏ index ∈ s, first index) -
      (∏ index ∈ s, second index)| ≤
      s.card * delta * bound ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert index rest hnot ih =>
      have hrestFirst :
          ∀ i ∈ rest, |first i| ≤ bound := by
        intro i hi
        exact hfirst i (Finset.mem_insert_of_mem hi)
      have hrestSecond :
          ∀ i ∈ rest, |second i| ≤ bound := by
        intro i hi
        exact hsecond i (Finset.mem_insert_of_mem hi)
      have hrestDiff :
          ∀ i ∈ rest,
            |first i - second i| ≤ delta := by
        intro i hi
        exact hdiff i (Finset.mem_insert_of_mem hi)
      have hrest := ih hrestFirst hrestSecond hrestDiff
      have hfirstProd :=
        finset_abs_prod_le_pow rest first bound hrestFirst
      have hsecondIndex :
          |second index| ≤ bound :=
        hsecond index (by simp)
      have hdiffIndex :
          |first index - second index| ≤ delta :=
        hdiff index (by simp)
      have htermOne :
          |first index - second index| *
              |∏ i ∈ rest, first i| ≤
            delta * bound ^ rest.card :=
        mul_le_mul hdiffIndex hfirstProd
          (abs_nonneg _) hdelta
      have htermTwo :
          |second index| *
              |(∏ i ∈ rest, first i) -
                (∏ i ∈ rest, second i)| ≤
            bound *
              (rest.card * delta *
                bound ^ rest.card) :=
        mul_le_mul hsecondIndex hrest
          (abs_nonneg _) (by linarith)
      have hpowLe :
          bound ^ rest.card ≤
            bound ^ (rest.card + 1) := by
        rw [pow_succ]
        nlinarith [pow_nonneg (by linarith : 0 ≤ bound) rest.card]
      simp only [Finset.prod_insert hnot,
        Finset.card_insert_of_notMem hnot,
        Nat.cast_add, Nat.cast_one]
      calc
        |first index * (∏ i ∈ rest, first i) -
            second index *
              (∏ i ∈ rest, second i)| =
          |(first index - second index) *
              (∏ i ∈ rest, first i) +
            second index *
              ((∏ i ∈ rest, first i) -
                (∏ i ∈ rest, second i))| := by
          congr 1
          ring
        _ ≤ |(first index - second index) *
                (∏ i ∈ rest, first i)| +
              |second index *
                ((∏ i ∈ rest, first i) -
                  (∏ i ∈ rest, second i))| :=
          abs_add_le _ _
        _ ≤ delta * bound ^ rest.card +
              bound *
                (rest.card * delta *
                  bound ^ rest.card) := by
          rw [abs_mul, abs_mul]
          exact add_le_add htermOne htermTwo
        _ ≤ delta * bound ^ (rest.card + 1) +
              bound *
                (rest.card * delta *
                  bound ^ rest.card) := by
          exact add_le_add_left
            (mul_le_mul_of_nonneg_left hpowLe hdelta) _
        _ = (rest.card + 1) * delta *
              bound ^ (rest.card + 1) := by
          rw [pow_succ]
          ring

/-- A coordinatewise perturbation of an `n × n` real matrix changes
the determinant by at most `n! · n · delta · bound^n`, provided both
matrices have entries bounded by `bound ≥ 1`. -/
theorem matrix_abs_det_sub_det_le
    {n : ℕ}
    (first second : Matrix (Fin n) (Fin n) ℝ)
    (bound delta : ℝ)
    (hbound : 1 ≤ bound)
    (hdelta : 0 ≤ delta)
    (hfirst : ∀ row column,
      |first row column| ≤ bound)
    (hsecond : ∀ row column,
      |second row column| ≤ bound)
    (hdiff : ∀ row column,
      |first row column - second row column| ≤ delta) :
    |first.det - second.det| ≤
      (n.factorial : ℝ) * n * delta *
        bound ^ n := by
  have hsign (σ : Equiv.Perm (Fin n))
      (value : ℝ) :
      |Equiv.Perm.sign σ • value| =
        |value| := by
    rcases Int.units_eq_one_or
        (Equiv.Perm.sign σ) with h | h
    · simp [h]
    · simp [h]
  rw [Matrix.det_apply, Matrix.det_apply,
    ← Finset.sum_sub_distrib]
  calc
    |∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ •
          ∏ i : Fin n, first (σ i) i) -
        (Equiv.Perm.sign σ •
          ∏ i : Fin n, second (σ i) i))| ≤
      ∑ σ : Equiv.Perm (Fin n),
        |(Equiv.Perm.sign σ •
            ∏ i : Fin n, first (σ i) i) -
          (Equiv.Perm.sign σ •
            ∏ i : Fin n, second (σ i) i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm (Fin n),
        |(∏ i : Fin n, first (σ i) i) -
          (∏ i : Fin n, second (σ i) i)| := by
      congr 1
      ext σ
      rw [← smul_sub]
      exact hsign σ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n),
        (n : ℝ) * delta * bound ^ n := by
      apply Finset.sum_le_sum
      intro σ _
      simpa only [Finset.card_univ,
        Fintype.card_fin] using
        finset_abs_prod_sub_prod_le
          (Finset.univ : Finset (Fin n))
          (fun i => first (σ i) i)
          (fun i => second (σ i) i)
          bound delta hbound hdelta
          (by intro i _; exact hfirst (σ i) i)
          (by intro i _; exact hsecond (σ i) i)
          (by intro i _; exact hdiff (σ i) i)
    _ = (n.factorial : ℝ) * n * delta *
          bound ^ n := by
      simp only [Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]
      ring

/-- A bound on the first matrix and an entrywise error bound suffice;
the second matrix is bounded by the triangle inequality. -/
theorem matrix_abs_det_sub_det_le_of_first_bound
    {n : ℕ}
    (first second : Matrix (Fin n) (Fin n) ℝ)
    (firstBound delta : ℝ)
    (hfirstBound : 0 ≤ firstBound)
    (hdelta : 0 ≤ delta)
    (hfirst : ∀ row column,
      |first row column| ≤ firstBound)
    (hdiff : ∀ row column,
      |first row column - second row column| ≤ delta) :
    |first.det - second.det| ≤
      (n.factorial : ℝ) * n * delta *
        (1 + firstBound + delta) ^ n := by
  have hbound : 1 ≤ 1 + firstBound + delta := by
    linarith
  apply matrix_abs_det_sub_det_le
    first second (1 + firstBound + delta)
    delta hbound hdelta
  · intro row column
    exact (hfirst row column).trans (by linarith)
  · intro row column
    have htriangle :
        |second row column| ≤
          |first row column| +
            |first row column - second row column| := by
      calc
        |second row column| =
            |first row column +
              (second row column - first row column)| := by
          congr 1
          ring
        _ ≤ |first row column| +
              |second row column - first row column| :=
          abs_add_le _ _
        _ = |first row column| +
              |first row column - second row column| := by
          rw [abs_sub_comm]
    linarith [hfirst row column, hdiff row column]
  · exact hdiff

end SymPlGH.Core
