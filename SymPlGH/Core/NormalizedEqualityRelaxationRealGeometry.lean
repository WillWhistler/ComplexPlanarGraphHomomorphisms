module

public import SymPlGH.Core.NormalizedEqualityRelaxation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Batteries.Data.List.Count
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Group.Compact
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.MetricSpace.CantorScheme
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Separation.CountableSeparatingOn
public import Mathlib.Topology.WithTopology

/-!
# Real boxes for the normalized LP relaxation

An exact feasible point supplies a full-dimensional box inside every
positive row-scaled relaxation. The relaxed mass and coordinate lower
bounds supply a uniform outer box.
-/

@[expose] public section

namespace SymPlGH.Core

open Matrix MeasureTheory
open scoped Classical BigOperators

/-- The closed coordinate box of radius `ε` around `x` lies in the
real relaxed system. -/
theorem normalizedEqualityRelaxed_innerBox
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (ε : ℝ) (x : Fin n → ℝ)
    (hx : ∀ j, 0 ≤ x j)
    (hsolve : A *ᵥ x = b)
    (hmass : (∑ j : Fin n, x j) = 1) :
    Set.Icc (fun j => x j - ε) (fun j => x j + ε) ⊆
      {y | normalizedEqualityRelaxed A b ε y} := by
  intro y hy
  apply normalizedEqualityRelaxed_of_close_feasible
    A b ε x y hx hsolve hmass
  intro j
  have hl : x j - ε ≤ y j := hy.1 j
  have hu : y j ≤ x j + ε := hy.2 j
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The inner coordinate box has the stated positive real volume. -/
theorem normalizedEqualityRelaxed_innerBox_volume
    {n : ℕ} (x : Fin n → ℝ) (ε : ℝ) (hε : 0 ≤ ε) :
    (volume (Set.Icc (fun j => x j - ε)
      (fun j => x j + ε))).toReal = (2 * ε) ^ n := by
  have hbound :
      (fun j : Fin n => x j - ε) ≤
        (fun j : Fin n => x j + ε) := by
    intro j
    linarith
  calc
    _ = ∏ j : Fin n, ((x j + ε) - (x j - ε)) :=
      Real.volume_Icc_pi_toReal hbound
    _ = ∏ _j : Fin n, (2 * ε) := by
      apply Finset.prod_congr rfl
      intro j _
      ring
    _ = (2 * ε) ^ n := by simp

/-- A positive tolerance gives the inner box positive volume. -/
theorem normalizedEqualityRelaxed_innerBox_volume_pos
    {n : ℕ} (x : Fin n → ℝ) (ε : ℝ) (hε : 0 < ε) :
    0 < (volume (Set.Icc (fun j => x j - ε)
      (fun j => x j + ε))).toReal := by
  rw [normalizedEqualityRelaxed_innerBox_volume x ε hε.le]
  exact pow_pos (by linarith) _

/-- Every real relaxed point lies in a box whose side lengths depend
only on the dimension and tolerance. -/
theorem normalizedEqualityRelaxed_outerBox
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (ε : ℝ) (hε : 0 ≤ ε) :
    {y | normalizedEqualityRelaxed A b ε y} ⊆
      Set.Icc (fun _ : Fin n => -ε)
        (fun _ => 1 + 2 * (n : ℝ) * ε) := by
  intro y hy
  constructor
  · intro j
    exact hy.1 j
  · intro j
    exact normalizedEqualityRelaxed_coordinate_le
      A b ε hε y hy j

end SymPlGH.Core
