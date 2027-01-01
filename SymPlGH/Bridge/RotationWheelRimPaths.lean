module

public import SymPlGH.Bridge.RotationWheelComponents
public import SymPlGH.Source.CircleClippedThreeBandPath

/-!
# The outside paths of the drawn wheel rim

Each rim step follows its outgoing spoke to the rim, its one
rim edge, and the next spoke back to the centre circle. Steps
whose two pairs of ports are disjoint use separated bands and
rim disks. The paths avoid the interior of the centre disk.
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

omit [Fintype V] [Fintype E] in
theorem turn_from_spoke (a : Dart E) :
    ((graph R).dartPair ((spokeCenter a).1,!(spokeCenter a).2)).1 =
      ((graph R).dartPair (rimNext a)).1 := rfl

omit [Fintype V] [Fintype E] in
theorem turn_to_spoke (a : Dart E) :
    ((graph R).dartPair ((rimNext a).1,!(rimNext a).2)).1 =
      ((graph R).dartPair (spokeRim (R.rotation a))).1 := rfl

omit [Fintype E] [DecidableEq (Dart E)] in
private theorem firstTurn_distinct (a : Dart E) : ((spokeCenter a).1,!(spokeCenter a).2) ≠ rimNext a := by
  simp [spokeCenter,rimNext]

omit [Fintype V] [Fintype E] in
private theorem lastTurn_distinct (a : Dart E) :
    ((rimNext a).1,!(rimNext a).2) ≠ spokeRim (R.rotation a) := by
  simp [rimNext,spokeRim]

variable {d : PolygonalDrawing (graph R)} {D : d.TwoSidedStripData} {positive : Bool}
    {rays : Dart (Edge E) → Plane} {F : ∀ a, D.EndpointFan positive a (rays a)}
    (C : CircleClipping F (ContinuousMap.id unitInterval))

/-- Join the two literal centre sockets named by a consecutive
pair of original darts. -/
def rimPath (a : Dart E) :
    Path (C.port (spokeCenter a) 0) (C.port (spokeCenter (R.rotation a)) 0) :=
  C.threeBandPath (spokeCenter a) (rimNext a) (spokeRim (R.rotation a))
    (turn_from_spoke R a) (turn_to_spoke R a)

private def rimDisks (a : Dart E) : Set (Vertex V E) :=
  {Sum.inl a,Sum.inl (R.rotation a)}

private def pathEdges (a : Dart E) : Set (Edge E) :=
  {(spokeCenter a).1,(rimNext a).1,(spokeCenter (R.rotation a)).1}

private theorem rimPath_range (a : Dart E) :
    Set.range (rimPath R C a) ⊆ C.clippedRegion (rimDisks R a) (pathEdges R a) := by
  exact C.threeBandPath_subset_clippedRegion (spokeCenter a) (rimNext a) (spokeRim (R.rotation a))
    (turn_from_spoke R a) (turn_to_spoke R a) (firstTurn_distinct a) (lastTurn_distinct R a)

/-- The interior points of a rim path lie outside the central disc. -/
theorem rimPath_exterior (a : Dart E) (t : unitInterval) (interior : Inside t) :
    C.radius < rayLength (rimPath R C a t-d.drawing.point (.inr (G.dartPair a).1)) :=
  C.threeBandPath_outside (spokeCenter a) (rimNext a) (spokeRim (R.rotation a))
    (.inr (G.dartPair a).1) (turn_from_spoke R a) (turn_to_spoke R a)
    (firstTurn_distinct a) (lastTurn_distinct R a) (Sum.inl_ne_inr) (Sum.inl_ne_inr) t interior

omit [Fintype V] [Fintype E] in
private theorem disjoint_rimDisks {a b : Dart E}
    (different : a ≠ b) (across : a ≠ R.rotation b) (along : R.rotation a ≠ b) :
    Disjoint (rimDisks R a) (rimDisks R b) := by
  have last := R.rotation.injective.ne different
  apply Set.disjoint_left.mpr
  intro v first second
  simp only [rimDisks,Set.mem_insert_iff,Set.mem_singleton_iff] at first second
  rcases first with rfl | rfl <;> rcases second with second | second
  · exact different (Sum.inl.inj second)
  · exact across (Sum.inl.inj second)
  · exact along (Sum.inl.inj second)
  · exact last (Sum.inl.inj second)

omit [Fintype V] [Fintype E] in
private theorem disjoint_pathEdges {a b : Dart E}
    (different : a ≠ b) (across : a ≠ R.rotation b) (along : R.rotation a ≠ b) :
    Disjoint (pathEdges R a) (pathEdges R b) := by
  have last := R.rotation.injective.ne different
  apply Set.disjoint_left.mpr
  intro e first second
  simp only [pathEdges,Set.mem_insert_iff,Set.mem_singleton_iff] at first second
  rcases first with rfl | rfl | rfl <;> rcases second with second | second | second <;>
    simp [spokeCenter,rimNext,-RotationRows.rotation_apply] at second <;> contradiction

omit [Fintype V] [Fintype E] in
private theorem pathEdge_away_rimDisks {a b : Dart E}
    (different : a ≠ b) (across : a ≠ R.rotation b) (along : R.rotation a ≠ b)
    (e : Edge E) (member : e ∈ pathEdges R a) :
    (graph R).src e ∉ rimDisks R b ∧ (graph R).dst e ∉ rimDisks R b := by
  have last := R.rotation.injective.ne different
  simp only [pathEdges,Set.mem_insert_iff,Set.mem_singleton_iff] at member
  rcases member with rfl | rfl | rfl <;>
    simp [graph,rimDisks,spokeCenter,rimNext,-RotationRows.rotation_apply] <;> tauto

/-- Disjoint pairs of original rim ends have disjoint physical
outside paths, even in a multigraph with parallel connectors. -/
theorem rimPaths_disjoint {a b : Dart E}
    (different : a ≠ b) (across : a ≠ R.rotation b) (along : R.rotation a ≠ b) :
    Disjoint (Set.range (rimPath R C a)) (Set.range (rimPath R C b)) :=
  (C.clippedRegions_disjoint (disjoint_rimDisks R different across along)
    (disjoint_pathEdges R different across along) (pathEdge_away_rimDisks R different across along)
    (pathEdge_away_rimDisks R different.symm along.symm across.symm)).mono
      (rimPath_range R C a) (rimPath_range R C b)

end SymPlGH.Bridge.RotationWheel
