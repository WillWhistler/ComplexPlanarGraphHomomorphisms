module

public import SymPlGH.Problem.RotationWheelRadialTails
public import PlanarHom.PlanarPolygonalization

/-!
# Draw the original edges along the clipped wheel

The original edge is the source radial segment, its rail, and
the final radial segment in reverse. Keeping the original edge
names gives a plane drawing whose outgoing rays are the measured
spoke rays.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationWheel

open Set unitInterval
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData
open PlanarHom.PlanarityLRRealization PlanarHom.RadialPottsAssemblyGeometry

variable {V E : Type} [Fintype V] [Fintype E] {G : MultiGraph V E}
  [DecidableEq (Dart E)] (R : RotationRows G)
  {d : PolygonalDrawing (graph R)} {D : d.TwoSidedStripData} {positive : Bool}
  {rays : Dart (Edge E) → Plane} {F : ∀ a, D.EndpointFan positive a (rays a)}
  (C : CircleClipping F (ContinuousMap.id I))

abbrev originalPoint (v : V) : Plane := d.drawing.point (.inr v)

/-- The path drawing an original edge: from the source along its spoke, around the wheel, and back
    along the target spoke. -/
def originalPath (e : E) :
    Path (originalPoint R (d := d) (G.src e)) (originalPoint R (d := d) (G.dst e)) :=
  (spokeTail C (e,true)).trans ((railPath R C e).trans (spokeTail C (e,false)).symm)

private theorem tail_meets_railAtTarget {e : E} (z : Plane)
    (rail : z ∈ range (railPath R C e)) (tail : z ∈ range (spokeTail C (e,false))) :
    z = spokeSocket C (e,false) := by
  obtain ⟨t,rfl⟩ := rail
  obtain ⟨s,equal⟩ := tail
  rcases (railPath_spokeTail_contact C equal.symm).2 with ⟨wrong,_⟩ | ⟨_,rfl⟩
  · cases congrArg Prod.snd wrong
  · exact (railPath R C e).target

theorem originalPath_graphArc (e : E) : Polygonal.GraphArc (originalPath R C e) := by
  let left := spokeTail C (e,true)
  let middle := railPath R C e
  let right := spokeTail C (e,false)
  have last : Function.Injective right.symm :=
    (spokeTail_injective C (e,false)).comp unitInterval.symm_involutive.injective
  have stem : Function.Injective (middle.trans right.symm) := by
    apply Polygonal.path_trans_injective middle right.symm (railPath_injective R C e) last
    intro z rail tail
    rw [Path.symm_range] at tail
    exact tail_meets_railAtTarget R C z rail tail
  apply Polygonal.graphArc_trans left (middle.trans right.symm) (spokeTail_injective C (e,true)) stem
  intro z first other
  rw [Path.trans_range,Path.symm_range] at other
  obtain ⟨s,rfl⟩ := first
  rcases other with ⟨t,equal⟩ | ⟨t,equal⟩
  · rcases (railPath_spokeTail_contact C equal).2 with ⟨_,rfl⟩ | ⟨wrong,_⟩
    · exact Or.inl (equal ▸ middle.source)
    · cases congrArg Prod.snd wrong
  · obtain ⟨site,_,same | zero⟩ := spokeTail_intersection C equal.symm
    · cases congrArg Prod.snd same
    · exact Or.inr ⟨zero ▸ left.source,congrArg (fun v => d.drawing.point (.inr v)) site⟩

private theorem rail_avoids_originalPoint (e : E) (t : I) (v : V) :
    railPath R C e t ≠ d.drawing.point (.inr v) := by
  intro equal
  have disk : railPath R C e t ∈ C.hostDisk (.inr v) := by
    rw [equal]
    change rayLength (d.drawing.point (.inr v) - d.drawing.point (.inr v)) ≤ C.radius
    simpa [rayLength] using C.radius_pos.le
  rcases (railPath_mem_hostDisk_iff R C e v t).mp disk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [Path.source] at equal
    have hit := (spokeTail C (e,true)).target.trans equal
    exact zero_ne_one ((spokeTail_eq_center C hit).2.symm)
  · rw [Path.target] at equal
    have hit := (spokeTail C (e,false)).target.trans equal
    exact zero_ne_one ((spokeTail_eq_center C hit).2.symm)

private theorem originalPath_range (e : E) :
    range (originalPath R C e) = range (spokeTail C (e,true)) ∪
      (range (railPath R C e) ∪ range (spokeTail C (e,false))) := by
  have outer := Path.trans_range (spokeTail C (e,true)) ((railPath R C e).trans (spokeTail C (e,false)).symm)
  have inner := Path.trans_range (railPath R C e) (spokeTail C (e,false)).symm
  rw [Path.symm_range] at inner
  exact outer.trans (congrArg (fun s => range (spokeTail C (e,true)) ∪ s) inner)

theorem originalPath_avoids (e : E) {t : I} (interior : Inside t) (v : V) :
    originalPath R C e t ≠ originalPoint R (d := d) v := by
  intro equal
  have lies : originalPath R C e t ∈ range (originalPath R C e) := ⟨t,rfl⟩
  rw [originalPath_range] at lies
  rcases lies with ⟨s,tail⟩ | ⟨s,rail⟩ | ⟨s,tail⟩
  · have site : G.src e = v := (spokeTail_eq_center C (tail.trans equal)).1
    exact (originalPath_graphArc R C e).interior_ne_source interior (site.symm ▸ equal)
  · exact rail_avoids_originalPoint R C e s v (rail.trans equal)
  · have site : G.dst e = v := (spokeTail_eq_center C (tail.trans equal)).1
    exact (originalPath_graphArc R C e).interior_ne_target interior (site.symm ▸ equal)

theorem different_originalPaths_contact {e f : E} (apart : e ≠ f) (z : Plane)
    (left : z ∈ range (originalPath R C e)) (right : z ∈ range (originalPath R C f)) :
    ∃ v, z = originalPoint R (d := d) v := by
  have tails (a b : Bool) (s t : I)
      (left : spokeTail C (e,a) s = z) (right : spokeTail C (f,b) t = z) :
      ∃ v, z = originalPoint R (d := d) v := by
    rcases (spokeTail_intersection C (left.trans right.symm)).2.2 with same | zero
    · exact (apart (congrArg Prod.fst same)).elim
    · exact ⟨(G.dartPair (e,a)).1,left ▸ (zero ▸ (spokeTail C (e,a)).source)⟩
  have railTail {x y : E} (different : x ≠ y) (b : Bool) (s t : I)
      (rail : railPath R C x s = z) (tail : spokeTail C (y,b) t = z) : False := by
    rcases (railPath_spokeTail_contact C (rail.trans tail.symm)).2 with ⟨same,_⟩ | ⟨same,_⟩
    all_goals exact different (congrArg Prod.fst same).symm
  simp only [originalPath_range,Set.mem_union] at left right
  rcases left with ⟨s,left⟩ | ⟨s,left⟩ | ⟨s,left⟩ <;>
    rcases right with ⟨t,right⟩ | ⟨t,right⟩ | ⟨t,right⟩
  · exact tails true true s t left right
  · exact (railTail apart.symm true t s right left).elim
  · exact tails true false s t left right
  · exact (railTail apart true s t left right).elim
  · exact (Set.disjoint_left.mp (railPaths_disjoint R C apart) ⟨s,left⟩ ⟨t,right⟩).elim
  · exact (railTail apart false s t left right).elim
  · exact tails false true s t left right
  · exact (railTail apart.symm false t s right left).elim
  · exact tails false false s t left right

/-- The graph of original occurrences on the exact clipped centre vertices. -/
def originalDrawing : PlaneDrawing G where
  point := originalPoint R (d := d)
  point_injective := fun _ _ equal => Sum.inr.inj (d.drawing.point_injective equal)
  curve e := (originalPath R C e).toContinuousMap
  curve_zero e := (originalPath R C e).source
  curve_one e := (originalPath R C e).target
  interior_injective e f s t hs ht equal := by
    by_cases same : e = f
    · subst f
      exact ⟨rfl,(originalPath_graphArc R C e).interior_injective hs ht equal⟩
    · obtain ⟨v,hit⟩ := different_originalPaths_contact R C same (originalPath R C e s)
        ⟨s,rfl⟩ ⟨t,equal.symm⟩
      exact (originalPath_avoids R C e hs v hit).elim
  interior_avoids e _ ht v := originalPath_avoids R C e ht v

end SymPlGH.Bridge.RotationWheel
