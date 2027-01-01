module

public import PlanarHom.PlaneDrawingBoundaryGluing
public import Mathlib.Topology.Path

/-!
# Add simple paths at their actual boundary vertices

The old drawing stays fixed. New paths may touch the old support
at their named endpoints, and they meet each other only at
endpoints. The new points avoid the old support.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval

variable {V E W F : Type} {G : MultiGraph V E} {H : MultiGraph (V ⊕ W) F}

theorem simplePath_offEnds {a b : Plane} (p : Path a b)
    (simple : Function.Injective p) (t : I) (inside : Inside t) :
    p t ∉ ({a,b} : Set Plane) := by
  intro endPoint
  rcases mem_insert_iff.mp endPoint with start | finish
  · exact inside.1.ne' (congrArg Subtype.val (simple (start.trans p.source.symm)))
  · exact inside.2.ne (congrArg Subtype.val (simple ((mem_singleton_iff.mp finish).trans p.target.symm)))

/-- Use the original boundary gluing graph on individually measured
paths. The old vertices and edge curves stay at their original names. -/
def glueAtBoundaryPaths (d : PlaneDrawing G) (fresh : W → Plane)
    (named : Function.Injective fresh) (freshOff : ∀ w, fresh w ∉ d.support)
    (paths : ∀ e : F, Path ((Sum.elim d.point fresh) (H.src e)) ((Sum.elim d.point fresh) (H.dst e)))
    (simple : ∀ e, Function.Injective (paths e))
    (offOld : ∀ e t, Inside t → paths e t ∉ d.support)
    (meet : ∀ e f, e ≠ f → range (paths e) ∩ range (paths f) ⊆
      {(Sum.elim d.point fresh) (H.src e),(Sum.elim d.point fresh) (H.dst e)})
    (avoid : ∀ e w, fresh w ∈ range (paths e) →
      fresh w ∈ ({(Sum.elim d.point fresh) (H.src e),(Sum.elim d.point fresh) (H.dst e)} : Set Plane)) :
    PlaneDrawing (G.glueAtBoundary H) where
  point := Sum.elim d.point fresh
  point_injective := by
    rintro (u | u) (v | v) equal
    · exact congrArg Sum.inl (d.point_injective equal)
    · exact (freshOff v (Or.inl ⟨u,equal⟩)).elim
    · exact (freshOff u (Or.inl ⟨v,equal.symm⟩)).elim
    · exact congrArg Sum.inr (named equal)
  curve := Sum.elim d.curve (fun e => (paths e).toContinuousMap)
  curve_zero := by
    rintro (e | e)
    · exact d.curve_zero e
    · exact (paths e).source
  curve_one := by
    rintro (e | e)
    · exact d.curve_one e
    · exact (paths e).target
  interior_injective := by
    rintro (e | e) (f | f) s t insideS insideT equal
    · have same := d.interior_injective e f s t insideS insideT equal
      exact ⟨congrArg Sum.inl same.1,same.2⟩
    · exact (offOld f t insideT (Or.inr (mem_iUnion_of_mem e ⟨s,equal⟩))).elim
    · exact (offOld e s insideS (Or.inr (mem_iUnion_of_mem f ⟨t,equal.symm⟩))).elim
    · rcases eq_or_ne e f with rfl | different
      · exact ⟨rfl,simple e equal⟩
      · exact (simplePath_offEnds (paths e) (simple e) s insideS
          (meet e f different ⟨mem_range_self s,⟨t,equal.symm⟩⟩)).elim
  interior_avoids := by
    rintro (e | e) t inside (v | v) equal
    · exact d.interior_avoids e t inside v equal
    · exact freshOff v (Or.inr (mem_iUnion_of_mem e ⟨t,equal⟩))
    · exact offOld e t inside (Or.inl ⟨v,equal.symm⟩)
    · exact simplePath_offEnds (paths e) (simple e) t inside (equal.symm ▸ avoid e v ⟨t,equal⟩)

end PlanarHom.MultiGraph.PlaneDrawing
