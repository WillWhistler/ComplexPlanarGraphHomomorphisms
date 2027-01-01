module

public import SymPlGH.Bridge.RotationWheel
public import SymPlGH.Source.CircleClippedThreeBandArc
public import PlanarHom.OccurrenceKasteleynTreeRouting

/-!
# Actual connectors along original wheel edges

An original edge follows its source spoke, its unique rim-to-rim
edge, and its target spoke. Its interior avoids every original
vertex disk. Distinct original edges use disjoint bands and rim
disks, including parallel edges and loops.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationWheel

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData
open PlanarHom.PlanarityLRRealization PlanarHom.RadialPottsAssemblyGeometry
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] {G : MultiGraph V E}
    [DecidableEq (Dart E)] (R : RotationRows G)

variable {d : PolygonalDrawing (graph R)} {D : d.TwoSidedStripData} {positive : Bool}
    {rays : Dart (Edge E) → Plane} {F : ∀ a, D.EndpointFan positive a (rays a)}
    (C : CircleClipping F (ContinuousMap.id unitInterval))

abbrev firstSpoke (e : E) : Dart (Edge E) := spokeCenter (e,true)
abbrev lastSpoke (e : E) : Dart (Edge E) := spokeRim (e,false)
abbrev middleEdge (e : E) : Dart (Edge E) := connector (e,true)

/-- Use the two literal old darts at the ends of the connector. -/
def railPath (e : E) :
    Path (C.port (spokeCenter (e,true)) 0) (C.port (spokeCenter (e,false)) 0) :=
  C.threeBandPath (firstSpoke e) (middleEdge e) (lastSpoke e) rfl rfl

private def railDisks (e : E) : Set (Vertex V E) := {Sum.inl (e,true),Sum.inl (e,false)}
private def railBands (e : E) : Set (Edge E) := {(firstSpoke e).1,(middleEdge e).1,(lastSpoke e).1}

private theorem railPath_range (e : E) :
    Set.range (railPath R C e) ⊆ C.clippedRegion (railDisks e) (railBands e) :=
  C.threeBandPath_subset_clippedRegion (firstSpoke e) (middleEdge e) (lastSpoke e) rfl rfl
    (by simp [firstSpoke,middleEdge,spokeCenter,connector])
    (by simp [lastSpoke,middleEdge,spokeRim,connector])

/-- The connector is an actual embedded interval, including when
both ends are different sockets on the same original disk. -/
theorem railPath_injective (e : E) : Function.Injective (railPath R C e) :=
  C.threeBandPath_injective (firstSpoke e) (middleEdge e) (lastSpoke e) rfl rfl
    (by simp [firstSpoke,middleEdge,spokeCenter,connector])
    (by simp [firstSpoke,lastSpoke,spokeCenter,spokeRim])
    (by simp [middleEdge,lastSpoke,connector,spokeRim])
    (by change Sum.inl (e,true) ≠ (Sum.inl (e,false) : Vertex V E); simp)
    Sum.inr_ne_inl Sum.inr_ne_inl Sum.inr_ne_inl Sum.inr_ne_inl

omit [Fintype V] [Fintype E] [DecidableEq (Dart E)] in
private theorem railDisks_disjoint {e f : E} (apart : e ≠ f) :
    Disjoint (railDisks (V := V) e) (railDisks f) := by
  apply Set.disjoint_left.mpr
  intro v own other
  simp only [railDisks,Set.mem_insert_iff,Set.mem_singleton_iff] at own other
  rcases own with rfl | rfl <;> rcases other with h | h <;>
    exact apart (congrArg Prod.fst (Sum.inl.inj h))

omit [Fintype V] [Fintype E] [DecidableEq (Dart E)] in
private theorem railBands_disjoint {e f : E} (apart : e ≠ f) :
    Disjoint (railBands e) (railBands f) := by
  apply Set.disjoint_left.mpr
  intro a own other
  simp only [railBands,Set.mem_insert_iff,Set.mem_singleton_iff] at own other
  rcases own with rfl | rfl | rfl <;> rcases other with h | h | h <;>
    simp [firstSpoke,middleEdge,lastSpoke,spokeCenter,connector,spokeRim,apart] at h

omit [Fintype V] [Fintype E] in
private theorem railBands_away_railDisks {e f : E} (apart : e ≠ f) (a : Edge E)
    (member : a ∈ railBands e) :
    (graph R).src a ∉ railDisks f ∧ (graph R).dst a ∉ railDisks f := by
  simp only [railBands,Set.mem_insert_iff,Set.mem_singleton_iff] at member
  rcases member with rfl | rfl | rfl <;>
    simp [graph,railDisks,firstSpoke,middleEdge,lastSpoke,spokeCenter,connector,spokeRim,apart]

/-- Different original occurrences produce disjoint closed paths. -/
theorem railPaths_disjoint {e f : E} (apart : e ≠ f) :
    Disjoint (Set.range (railPath R C e)) (Set.range (railPath R C f)) :=
  (C.clippedRegions_disjoint (railDisks_disjoint apart) (railBands_disjoint apart)
    (railBands_away_railDisks R apart) (railBands_away_railDisks R apart.symm)).mono
      (railPath_range R C e) (railPath_range R C f)

/-- Each interior point of an original connector lies strictly
outside every original vertex circle. -/
theorem railPath_outside (e : E) (v : V) (t : unitInterval) (interior : Inside t) :
    C.radius < rayLength (railPath R C e t-d.drawing.point (.inr v)) :=
  C.threeBandPath_outside (firstSpoke e) (middleEdge e) (lastSpoke e) (.inr v) rfl rfl
    (by simp [firstSpoke,middleEdge,spokeCenter,connector])
    (by simp [lastSpoke,middleEdge,spokeRim,connector]) Sum.inl_ne_inr Sum.inl_ne_inr t interior

/-- A connector meets an original disk exactly at the labelled
endpoints belonging to that disk. -/
theorem railPath_mem_hostDisk_iff (e : E) (v : V) (t : unitInterval) :
    railPath R C e t ∈ C.hostDisk (.inr v) ↔
      (t = 0 ∧ G.src e = v) ∨ (t = 1 ∧ G.dst e = v) := by
  have source : C.port (spokeCenter (e,true)) 0 ∈ C.hostDisk (.inr (G.src e)) :=
    C.port_mem_hostDisk ⟨spokeCenter (e,true),rfl⟩ 0
  have target : C.port (spokeCenter (e,false)) 0 ∈ C.hostDisk (.inr (G.dst e)) :=
    C.port_mem_hostDisk ⟨spokeCenter (e,false),rfl⟩ 0
  constructor
  · intro contact
    rcases eq_or_ne t 0 with rfl | later
    · rw [Path.source] at contact
      refine Or.inl ⟨rfl,?_⟩
      by_contra apart
      exact Set.disjoint_left.mp (C.disks_disjoint _ _ (fun h => apart (Sum.inr.inj h))) source contact
    rcases eq_or_ne t 1 with rfl | sooner
    · rw [Path.target] at contact
      refine Or.inr ⟨rfl,?_⟩
      by_contra apart
      exact Set.disjoint_left.mp (C.disks_disjoint _ _ (fun h => apart (Sum.inr.inj h))) target contact
    exact (not_le_of_gt (railPath_outside R C e v t (PlaneDrawing.inside_of_ne_endpoints later sooner)) contact).elim
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact (railPath R C e).source.symm ▸ source
    · exact (railPath R C e).target.symm ▸ target

/-- Any intersection recovers both the original occurrence and
the parameter on its route. -/
theorem railPath_joint_injective {e f : E} {s t : unitInterval}
    (equal : railPath R C e s = railPath R C f t) : e = f ∧ s = t := by
  by_cases same : e = f
  · subst f
    exact ⟨rfl,railPath_injective R C e equal⟩
  · exact (Set.disjoint_left.mp (railPaths_disjoint R C same) ⟨s,rfl⟩ ⟨t,equal.symm⟩).elim

end SymPlGH.Bridge.RotationWheel
