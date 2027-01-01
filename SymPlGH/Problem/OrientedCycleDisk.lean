module

public import SymPlGH.Problem.Numbered.NumberedCycleSideOrder
public import SymPlGH.Problem.DartArcGerms
public import SymPlGH.Problem.RadialSectors
public import PlanarHom.PlaneDiskSquareMap
public import PlanarHom.PlanarNeighborhoods
public import SymPlGH.Problem.ClosedDiskComplement

/-!
# The bounded side of the actual filled cycle

An ambient disk chart puts its boundary in the closure of each
open side. The same bounded side therefore has one angular
orientation along all the original cycle vertices.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Kasteleyn PlanarityLRRealization CirclePoleChart RadialPottsAssemblyGeometry Set

/-- The boundary of an ambient disk is shared by its connected
open interior and exterior. -/
theorem homeomorphicClosedDisk_boundarySides (H : Plane ≃ₜ Plane) :
    let U := H '' Metric.ball (0 : Plane) 1
    let W := (homeomorphicClosedDisk H)ᶜ
    let rim := H '' Metric.sphere (0 : Plane) 1
    IsOpen U ∧ IsOpen W ∧ IsPreconnected U ∧ IsPreconnected W ∧ Disjoint U W ∧
      rimᶜ = U ∪ W ∧ rim ⊆ closure U ∩ closure W := by
  let U := H '' Metric.ball (0 : Plane) 1
  let W := (homeomorphicClosedDisk H)ᶜ
  let rim := H '' Metric.sphere (0 : Plane) 1
  have uOpen : IsOpen U := H.isOpenMap _ Metric.isOpen_ball
  have wOpen : IsOpen W := (homeomorphicClosedDisk_isCompact H).isClosed.isOpen_compl
  have together : IsPreconnected U := (convex_ball _ _).isPreconnected.image _ H.continuous.continuousOn
  have inside : U ⊆ homeomorphicClosedDisk H := Set.image_mono Metric.ball_subset_closedBall
  have separate : Disjoint U W := Set.disjoint_left.mpr (fun _ a b => b (inside a))
  have outside : IsPreconnected W := by
    let family : Unit → Plane ≃ₜ Plane := fun _ => H
    have union : (⋃ u, homeomorphicClosedDisk (family u)) = homeomorphicClosedDisk H :=
      subset_antisymm (iUnion_subset (fun _ => Set.Subset.rfl)) (subset_iUnion (fun u => homeomorphicClosedDisk (family u)) ())
    have outsidePoint : H (2,0) ∈ W := by
      rintro ⟨q,inDisk,atPoint⟩
      have reads : q = (2,0) := H.injective atPoint
      rw [reads,Metric.mem_closedBall,dist_zero_right] at inDisk
      norm_num [Prod.norm_def] at inDisk
    rw [show W = (⋃ u, homeomorphicClosedDisk (family u))ᶜ from congrArg Set.compl union.symm]
    have existsPoint : ((⋃ u, homeomorphicClosedDisk (family u))ᶜ).Nonempty := ⟨H (2,0),by rw [union]; exact outsidePoint⟩
    exact (isPathConnected_compl_homeomorphicClosedDisks family
      (fun a b distinct => (distinct (Subsingleton.elim a b)).elim) existsPoint).isConnected.isPreconnected
  have partition : rimᶜ = U ∪ W := by
    change (H '' Metric.sphere _ _)ᶜ = H '' Metric.ball _ _ ∪ (H '' Metric.closedBall _ _)ᶜ
    rw [← H.image_compl,← H.image_compl,← Set.image_union]
    congr 1
    ext p
    simp only [mem_union,mem_compl_iff,Metric.mem_sphere,Metric.mem_ball,Metric.mem_closedBall,not_le]
    exact ⟨fun unequal => lt_or_gt_of_ne unequal,fun side => side.elim ne_of_lt ne_of_gt⟩
  refine ⟨uOpen,wOpen,together,outside,separate,partition,?_⟩
  intro p onRim
  constructor
  · rw [← H.image_closure,closure_ball _ (by norm_num : (1 : ℝ) ≠ 0)]
    exact Set.image_mono Metric.sphere_subset_closedBall onRim
  · change p ∈ closure (H '' Metric.closedBall 0 1)ᶜ
    rw [← H.image_compl,← H.image_closure,closure_compl,interior_closedBall']
    apply Set.image_mono _ onRim
    intro q same inside
    exact (Metric.mem_ball.mp inside).ne (Metric.mem_sphere.mp same)

namespace DirectedSimpleCycle

variable {V E : Type} {G : MultiGraph V E} (c : DirectedSimpleCycle G) (D : PlaneDrawing G)

end DirectedSimpleCycle
end PlanarHom.MultiGraph
