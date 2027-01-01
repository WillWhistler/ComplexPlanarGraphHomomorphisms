module

public import SymPlGH.Problem.DisjointCurveFills
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Card
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Ring.Action.Pointwise.Set
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.RingTheory.AlgebraTower
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.CountableCover
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.CantorScheme
public import Mathlib.Topology.MetricSpace.Perfect
public import Mathlib.Topology.Metrizable.Real

/-!
# Bounded fills and positive collars of plane circles

A plane homeomorphism supplies the closed disc and a thin collar
inside any open neighborhood of the fill. The common exterior
criterion makes a family of such fills disjoint.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set

private abbrev unitOpen : Set Plane := Metric.ball 0 1
abbrev ClosedDiskFamilies.unitClosed : Set Plane := Metric.closedBall 0 1
open ClosedDiskFamilies
abbrev shell : Set Plane := Metric.sphere 0 1

/-- The bounded closed disc with its actual ambient chart. -/
def homeomorphicClosedDisk (H : Plane ≃ₜ Plane) : Set Plane := H '' unitClosed

/-- A homeomorphic image of the closed disk is compact. -/
theorem homeomorphicClosedDisk_isCompact (H : Plane ≃ₜ Plane) :
    IsCompact (homeomorphicClosedDisk H) :=
  (isCompact_closedBall _ _).image H.continuous

/-- A slightly larger closed disk can be chosen inside the given
open neighborhood, keeping the original boundary and ports fixed. -/
theorem exists_homeomorphicClosedDisk_collar (H : Plane ≃ₜ Plane)
    {U : Set Plane} (openU : IsOpen U) (within : homeomorphicClosedDisk H ⊆ U) :
    ∃ r > (1 : ℝ), H '' Metric.closedBall (0 : Plane) r ⊆ U := by
  have pre : unitClosed ⊆ H ⁻¹' U := fun x mem => within ⟨x,mem,rfl⟩
  obtain ⟨δ,positive,safe⟩ :=
    (isCompact_closedBall (0 : Plane) 1).exists_cthickening_subset_open (openU.preimage H.continuous) pre
  rw [cthickening_closedBall positive.le zero_le_one (0 : Plane)] at safe
  refine ⟨δ+1,by linarith,?_⟩
  rintro _ ⟨x,mem,rfl⟩
  exact safe mem

private theorem disk_union (H : Plane ≃ₜ Plane) :
    H '' unitOpen ∪ H '' shell = homeomorphicClosedDisk H := by
  rw [← Set.image_union,Metric.ball_union_sphere]
  rfl

/-- The plane has real dimension greater than one. -/
theorem rank_plane_gt_one : 1 < Module.rank ℝ Plane := by
  change 1 < Module.rank ℝ (ℝ × ℝ)
  rw [rank_prod',Module.rank_self]
  norm_num

/-- The common unbounded complementary region stays outside a
closed disc whose boundary it avoids. -/
theorem disjoint_homeomorphicClosedDisk_of_unboundedRegion (H : Plane ≃ₜ Plane) {U : Set Plane}
    (connected : IsPreconnected U) (unbounded : ¬ Bornology.IsBounded U)
    (off : Disjoint U (H '' shell)) : Disjoint U (homeomorphicClosedDisk H) := by
  have separates : Disjoint (H '' unitOpen) (homeomorphicClosedDisk H)ᶜ :=
    Set.disjoint_left.mpr fun p hp h => h ((disk_union H) ▸ Or.inl hp)
  have covers : U ⊆ H '' unitOpen ∪ (homeomorphicClosedDisk H)ᶜ := by
    intro p hp
    by_cases inDisk : p ∈ homeomorphicClosedDisk H
    · rw [← disk_union H] at inDisk
      exact Or.inl (inDisk.resolve_right (Set.disjoint_left.mp off hp))
    · exact Or.inr inDisk
  rcases IsPreconnected.subset_or_subset (H.isOpenMap _ Metric.isOpen_ball)
    (homeomorphicClosedDisk_isCompact H).isClosed.isOpen_compl separates covers connected with inside | outside
  · exact False.elim (unbounded ((homeomorphicClosedDisk_isCompact H).isBounded.subset
      (inside.trans (disk_union H ▸ Set.subset_union_left))))
  · exact Set.disjoint_left.mpr fun p hp h => outside hp h

/-- Individual ambient charts yield simultaneously disjoint bounded
discs when every circle meets the closure of one common unbounded
component of their exterior. -/
theorem pairwise_disjoint_homeomorphicClosedDisk_of_commonExterior
    {I : Type} (H : I → Plane ≃ₜ Plane) {U : Set Plane}
    (connected : IsPreconnected U) (unbounded : ¬ Bornology.IsBounded U)
    (apart : Pairwise fun i j => Disjoint (H i '' shell) (H j '' shell))
    (off : ∀ i, Disjoint U (H i '' shell))
    (access : ∀ i, (H i '' shell ∩ closure U).Nonempty) :
    Pairwise fun i j => Disjoint (homeomorphicClosedDisk (H i)) (homeomorphicClosedDisk (H j)) := by
  have filled := pairwise_disjointCurveFills_of_commonExterior (fun i => H i '' shell) (fun i => H i '' unitOpen)
    (fun i => disk_union (H i) ▸ (homeomorphicClosedDisk_isCompact (H i)).isClosed)
    (fun i => (H i).isOpenMap _ Metric.isOpen_ball)
    (fun i => (isPreconnected_sphere rank_plane_gt_one (0 : Plane) 1).image _ (H i).continuous.continuousOn)
    (fun i => disk_union (H i) ▸
      ((Metric.isConnected_closedBall (x := (0 : Plane)) (r := 1) zero_le_one).isPreconnected.image _ (H i).continuous.continuousOn))
    (fun i => disk_union (H i) ▸ (homeomorphicClosedDisk_isCompact (H i)).isBounded)
    apart connected unbounded off access
  intro i j neq
  simpa only [disk_union] using filled neq

end PlanarHom.MultiGraph
