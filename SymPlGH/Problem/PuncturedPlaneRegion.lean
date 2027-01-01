module

public import PlanarHom.PlanarNeighborhoods
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Connected.Clopen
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
# Removing a point from an open plane region

A punctured ball is connected by its direction and positive height
coordinates. Its separation property then extends a separation of a
punctured open region across the missing point.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set

/-- Radial direction and strictly positive radius cover the open
ball with its centre removed. -/
theorem isPreconnected_puncturedPlaneBall (centre : Plane) (ε : ℝ) :
    IsPreconnected (Metric.ball centre ε \ {centre}) := by
  let radial : Plane × ℝ → Plane := fun z => centre + z.2 • z.1
  let params := Metric.sphere (0 : Plane) 1 ×ˢ Set.Ioo (0 : ℝ) ε
  have dimension : 1 < Module.rank ℝ Plane := by
    change 1 < Module.rank ℝ (ℝ × ℝ)
    rw [rank_prod',Module.rank_self]
    norm_num
  have connected : IsPreconnected params :=
    (isPreconnected_sphere dimension (0 : Plane) 1).prod (convex_Ioo _ _).isPreconnected
  have image : radial '' params = Metric.ball centre ε \ {centre} := by
    apply Set.Subset.antisymm
    · rintro p ⟨⟨u,t⟩,⟨unit,⟨pos,small⟩⟩,rfl⟩
      have angle : ‖u‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using unit
      have distance : dist (radial (u,t)) centre = t := by
        rw [dist_eq_norm]
        change ‖centre+t • u-centre‖ = t
        rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg pos.le,angle,mul_one]
      refine ⟨Metric.mem_ball.mpr (distance.trans_lt small),?_⟩
      intro atCenter
      change radial (u,t) = centre at atCenter
      rw [atCenter,dist_self] at distance
      exact pos.ne' distance.symm
    · rintro p ⟨small,away⟩
      let t := dist p centre
      let u : Plane := t⁻¹ • (p-centre)
      have pos : 0 < t := dist_pos.mpr away
      have unit : ‖u‖ = 1 := by
        dsimp [u]
        rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pos.le),← dist_eq_norm]
        exact inv_mul_cancel₀ pos.ne'
      refine ⟨(u,t),⟨by simpa only [Metric.mem_sphere,dist_zero_right] using unit,⟨pos,small⟩⟩,?_⟩
      change centre + t • (t⁻¹ • (p-centre)) = p
      rw [smul_smul,mul_inv_cancel₀ pos.ne',one_smul]
      abel
  rw [← image]
  exact connected.image radial (by dsimp [radial]; fun_prop)

/-- The puncture leaves an open connected plane region preconnected. -/
theorem IsPreconnected.diff_planePoint {U : Set Plane} (connected : IsPreconnected U)
    (openU : IsOpen U) {centre : Plane} (inside : centre ∈ U) : IsPreconnected (U \ {centre}) := by
  obtain ⟨ε,positive,ballIn⟩ := Metric.isOpen_iff.mp openU centre inside
  let ball := Metric.ball centre ε
  let punctured := ball \ {centre}
  let region := U \ {centre}
  have centreIn : centre ∈ ball := Metric.mem_ball_self positive
  have includeBall : punctured ⊆ region := fun _ h => ⟨ballIn h.1,h.2⟩
  have localConnected : IsPreconnected punctured := isPreconnected_puncturedPlaneBall centre ε
  apply isPreconnected_iff_subset_of_disjoint.mpr
  intro A B openA openB cover excludes
  have localChoice : punctured ⊆ A ∨ punctured ⊆ B := by
    apply (isPreconnected_iff_subset_of_disjoint.mp localConnected) A B openA openB (includeBall.trans cover)
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hit
    have conflict : p ∈ region ∩ (A ∩ B) := ⟨includeBall hit.1,hit.2⟩
    change region ∩ (A ∩ B) = ∅ at excludes
    rw [excludes] at conflict
    exact conflict
  have extend (L M : Set Plane) (openL : IsOpen L) (openM : IsOpen M)
      (covers : region ⊆ L ∪ M) (exclusive : region ∩ (L ∩ M) = ∅) (localLeft : punctured ⊆ L) : region ⊆ L := by
    let left := L ∪ ball
    let right := M \ {centre}
    have openLeft : IsOpen left := openL.union Metric.isOpen_ball
    have openRight : IsOpen right := openM.sdiff isClosed_singleton
    have all : U ⊆ left ∪ right := by
      intro x inU
      by_cases isCentre : x = centre
      · subst x
        exact Or.inl (Or.inr centreIn)
      · rcases covers ⟨inU,isCentre⟩ with l | r
        · exact Or.inl (Or.inl l)
        · exact Or.inr ⟨r,isCentre⟩
    have noShared : U ∩ (left ∩ right) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨inU,inLeft,⟨inM,away⟩⟩
      have inL : x ∈ L := inLeft.elim id (fun inBall => localLeft ⟨inBall,away⟩)
      have impossible : x ∈ region ∩ (L ∩ M) := ⟨⟨inU,away⟩,inL,inM⟩
      rw [exclusive] at impossible
      exact impossible
    rcases (isPreconnected_iff_subset_of_disjoint.mp connected) left right openLeft openRight all noShared with l | r
    · intro x hit
      exact (l hit.1).elim id (fun inBall => localLeft ⟨inBall,hit.2⟩)
    · exact False.elim ((r inside).2 rfl)
  rcases localChoice with localLeft | localRight
  · exact Or.inl (extend A B openA openB cover excludes localLeft)
  · exact Or.inr (extend B A openB openA (by simpa only [Set.union_comm B A] using cover)
      (by simpa only [Set.inter_comm B A] using excludes) localRight)

/-- A complementary component of an open plane set is open. -/
theorem isOpen_planeComponentIn {U : Set Plane} (openU : IsOpen U) (centre : Plane) :
    IsOpen (connectedComponentIn U centre) := by
  apply Metric.isOpen_iff.mpr
  intro x found
  obtain ⟨r,positive,fit⟩ := Metric.isOpen_iff.mp openU x (connectedComponentIn_subset U centre found)
  refine ⟨r,positive,?_⟩
  rw [connectedComponentIn_eq found]
  exact Metric.isPreconnected_ball.subset_connectedComponentIn (Metric.mem_ball_self positive) fit

end PlanarHom.MultiGraph
