module

public import PlanarHom.PolygonalArc
public import PlanarHom.RadialPottsAssemblyRibbonMiddle
public import PlanarHom.PlanarNeighborhoods
public import Mathlib.Topology.Order.Compact

/-!
# Connecting two marked accesses through one sweep face

The end accesses can be curved. Join their interior points in the
open face and trim at actual first intersections. The resulting
simple arc touches the complement only at the two named endpoints.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval RibbonDrawing

private def intervalPath {x y : Plane} (p : Path x y) (lo hi : I) (ordered : lo ≤ hi) :
    Path (p lo) (p hi) where
  toContinuousMap := p.toContinuousMap.comp (middleParameter lo hi ordered)
  source' := by change p (middleParameter lo hi ordered 0) = p lo; rw [middleParameter_zero]
  target' := by change p (middleParameter lo hi ordered 1) = p hi; rw [middleParameter_one]

private theorem intervalPath_range {x y : Plane} (p : Path x y) (lo hi : I) (ordered : lo ≤ hi) :
    range (intervalPath p lo hi ordered) ⊆ p '' Icc lo hi := by
  rintro _ ⟨t, rfl⟩
  exact ⟨middleParameter lo hi ordered t, middleParameter_bounds lo hi ordered t, rfl⟩

private theorem intervalPath_injective {x y : Plane} (p : Path x y) (simple : Function.Injective p)
    (lo hi : I) (ordered : lo < hi) :
    Function.Injective (intervalPath p lo hi ordered.le) :=
  simple.comp (middleParameter_strictMono lo hi ordered).injective

/-- Two simple paths ending and starting at the same point contain a
simple path between their distinct outer endpoints. Trim the first
path at its first contact with the second. -/
theorem exists_simplePath_of_joinedArcs {x y z : Plane} (p : Path x y) (q : Path y z)
    (pSimple : Function.Injective p) (qSimple : Function.Injective q) (distinct : x ≠ z) :
    ∃ r : Path x z, Function.Injective r ∧ range r ⊆ range p ∪ range q := by
  let contacts : Set I := p ⁻¹' range q
  have closed : IsClosed contacts := (isCompact_range q.continuous).isClosed.preimage p.continuous
  have nonempty : contacts.Nonempty := ⟨1, ⟨0, q.source.trans p.target.symm⟩⟩
  obtain ⟨s, first⟩ := closed.isCompact.exists_isLeast nonempty
  obtain ⟨t, meet⟩ := first.1
  have fromStart : p 0 = x := p.source
  have reachesEnd : q 1 = z := q.target
  by_cases early : s = 0
  · have begin : x = q t := fromStart.symm.trans (early ▸ meet.symm)
    have beforeEnd : t < 1 := lt_of_le_of_ne le_top (fun atEnd =>
      distinct (begin.trans (atEnd ▸ reachesEnd)))
    let r := (intervalPath q t 1 beforeEnd.le).cast begin reachesEnd.symm
    refine ⟨r, intervalPath_injective q qSimple t 1 beforeEnd, ?_⟩
    have image := intervalPath_range q t 1 beforeEnd.le
    exact (image.trans (image_subset_range _ _)).trans subset_union_right
  have afterStart : 0 < s := lt_of_le_of_ne bot_le (Ne.symm early)
  let left := (intervalPath p 0 s afterStart.le).cast fromStart.symm rfl
  have leftSimple : Function.Injective left := intervalPath_injective p pSimple 0 s afterStart
  have left_image : range left ⊆ p '' Icc (0 : I) s := intervalPath_range p 0 s afterStart.le
  by_cases endHere : t = 1
  · let r := left.cast rfl ((endHere ▸ meet : q 1 = p s).symm.trans reachesEnd).symm
    exact ⟨r, leftSimple, (left_image.trans (image_subset_range _ _)).trans subset_union_left⟩
  have beforeEnd : t < 1 := lt_of_le_of_ne le_top endHere
  let right := (intervalPath q t 1 beforeEnd.le).cast meet.symm reachesEnd.symm
  have rightSimple : Function.Injective right := intervalPath_injective q qSimple t 1 beforeEnd
  have rightImage : range right ⊆ range q :=
    (intervalPath_range q t 1 beforeEnd.le).trans (image_subset_range _ _)
  have onlySeam (u : Plane) (onLeft : u ∈ range left) (onRight : u ∈ range right) : u = p s := by
    obtain ⟨v, before, atU⟩ := left_image onLeft
    have contact : v ∈ contacts := by
      change p v ∈ range q
      rw [atU]
      exact rightImage onRight
    exact atU.symm.trans (congrArg p (le_antisymm before.2 (first.2 contact)))
  refine ⟨left.trans right, Polygonal.path_trans_injective left right leftSimple rightSimple onlySeam, ?_⟩
  rw [Path.trans_range]
  exact union_subset_union (left_image.trans (image_subset_range _ _)) rightImage

end PlanarHom.MultiGraph
