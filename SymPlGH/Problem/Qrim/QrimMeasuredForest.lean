module

public import SymPlGH.Problem.Qrim.QrimDirectSum
public import SymPlGH.Problem.ExactRibbonChartExtension
public import SymPlGH.Problem.Measured.MeasuredForestContour

/-!
# The original column contacts around a row-return tree

Choose a spanning tree in each exact original return component and
thicken only its vertex plates and tree strips. All other original
darts, including both ends of a loop, keep their positions on the
measured contour. A Q rim reads its column contacts from that word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing
open MultiGraph.Kasteleyn SymPlGH.Source Set PlaneOrientation
open scoped Classical

variable {V E : Type} {G : MultiGraph V E}

/-- The original return occurrences and all original vertices of one
component, including a singleton with no selected edge. -/
def qrimReturnComponent (returns : Finset E) (c : G.Components returns) : G.SelectedSubgraph where
  vertices := {v | Quotient.mk (G.componentSetoid returns) v = c}
  edges := {e | e ∈ returns ∧ Quotient.mk (G.componentSetoid returns) (G.src e) = c}
  source_mem _ mem := mem.2
  target_mem e mem := (Quotient.sound (Relation.EqvGen.rel _ _ ⟨e, mem.1, rfl, rfl⟩)).symm.trans mem.2

/-- Any two vertices of a return component are connected within it. -/
theorem qrimReturnComponent_reaches (returns : Finset E) (c : G.Components returns)
    {v w : V} (vAt : v ∈ (qrimReturnComponent returns c).vertices)
    (wAt : w ∈ (qrimReturnComponent returns c).vertices) :
    (qrimReturnComponent returns c).Reachable v w := by
  let body := qrimReturnComponent returns c
  apply (body.reachable_iff_namedEdgeConnected vAt).mpr
  have joined : G.componentSetoid returns v w := Quotient.exact (vAt.trans wAt.symm)
  have lift {x y : V} (same : G.componentSetoid returns x y) :
      Quotient.mk (G.componentSetoid returns) x = c → NamedEdgeConnected G.src G.dst body.edges x y := by
    induction same with
    | rel x y hit =>
      obtain ⟨e,mem,rfl,rfl⟩ := hit
      exact fun atRow => Relation.EqvGen.rel _ _ ⟨e, ⟨mem,atRow⟩, rfl, rfl⟩
    | refl x => exact fun _ => Relation.EqvGen.refl x
    | symm x y old ih =>
      exact fun atRow => (ih ((Quotient.sound old).trans atRow)).symm
    | trans x y z first last ihFirst ihLast =>
      exact fun atRow => Relation.EqvGen.trans _ _ _ (ihFirst atRow)
        (ihLast ((Quotient.sound first).symm.trans atRow))
  exact lift joined vAt

/-- The selected tree, disk and measured word agree at every original named
dart. The tree only changes which darts the boundary crosses. -/
structure QrimComponentContour {D : PlaneDrawing G} (atlas : ExactRibbonAtlas D) (returns : Finset E)
    (c : G.Components returns) where
  tree : G.SelectedSubgraph
  chart : Plane ≃ₜ Plane
  word : List (Dart E)
  vertexRead : ∀ v, v ∈ tree.vertices ↔ Quotient.mk (G.componentSetoid returns) v = c
  edgeRead : ∀ e ∈ tree.edges, e ∈ returns
  forest : NamedEdgeForest G.src G.dst tree.edges
  diskRead : homeomorphicClosedDisk chart = selectedRibbon (fun v => (atlas.vertex v).rayAligned) atlas.strip tree
  wordRead : ∀ a, a ∈ word ↔ (G.dartPair a).1 ∈ tree.vertices ∧ a.1 ∉ tree.edges
  winding : ∃ base, ∃ ordered : BasedRimWord (originalDartCutPoint (fun v => (atlas.vertex v).rayAligned)) D.support
    (frontier (homeomorphicClosedDisk chart)) base word, ordered.HasWinding 1

/-- The word of a component contour has no repeated darts. -/
theorem QrimComponentContour.word_nodup {D : PlaneDrawing G} {atlas : ExactRibbonAtlas D} {returns : Finset E}
    {c : G.Components returns} (C : QrimComponentContour atlas returns c) : C.word.Nodup := by
  obtain ⟨_, word, _⟩ := C.winding
  exact word.nodup

private theorem treeStrip_on_vertex {D : PlaneDrawing G} {atlas : ExactRibbonAtlas D} {returns : Finset E}
    {c : G.Components returns} (row : QrimComponentContour atlas returns c) (e : row.tree.edges)
    (v : V) {p : Plane} (band : p ∈ (atlas.strip e.val).closedStrip)
    (disk : p ∈ (atlas.vertex v).rayAligned.disk) : v ∈ row.tree.vertices := by
  obtain ⟨⟨x,y⟩,⟨xAt,yAt⟩,rfl⟩ := band
  have atCap := ((atlas.strip e.val).contact v x y xAt (abs_le.mpr yAt)).mp disk
  rcases atCap with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact row.tree.source_mem _ e.property
  · exact row.tree.target_mem _ e.property

/-- These are simultaneous disks in the same drawn atlas. Distinct return
components have disjoint closed tree collars, including all cap intervals. -/
theorem QrimComponentContour.disjoint {D : PlaneDrawing G} {atlas : ExactRibbonAtlas D} {returns : Finset E}
    {a b : G.Components returns} (C : QrimComponentContour atlas returns a)
    (E : QrimComponentContour atlas returns b) (apart : a ≠ b) :
    Disjoint (homeomorphicClosedDisk C.chart) (homeomorphicClosedDisk E.chart) := by
  have cannot (v : V) (one : v ∈ C.tree.vertices) (two : v ∈ E.tree.vertices) : False :=
    apart (((C.vertexRead v).mp one).symm.trans ((E.vertexRead v).mp two))
  rw [C.diskRead,E.diskRead]
  refine Set.disjoint_left.mpr (fun p inside outside => ?_)
  rcases inside with c | c <;> rcases outside with d | d
  · obtain ⟨v, hv⟩ := mem_iUnion.mp c
    obtain ⟨w, hw⟩ := mem_iUnion.mp d
    have different : v.val ≠ w.val := fun same => cannot v.val v.property (same.symm ▸ w.property)
    have separate := atlas.disks different
    exact Set.disjoint_left.mp separate
      (by simpa only [ExactDrawingVertexDisk.rayAligned_disk] using hv)
      (by simpa only [ExactDrawingVertexDisk.rayAligned_disk] using hw)
  · obtain ⟨v, hv⟩ := mem_iUnion.mp c
    obtain ⟨f, hf⟩ := mem_iUnion.mp d
    exact cannot v.val v.property (treeStrip_on_vertex E f v.val hf hv)
  · obtain ⟨e, he⟩ := mem_iUnion.mp c
    obtain ⟨w, hw⟩ := mem_iUnion.mp d
    exact cannot w.val (treeStrip_on_vertex C e w.val he hw) w.property
  · obtain ⟨e, he⟩ := mem_iUnion.mp c
    obtain ⟨f, hf⟩ := mem_iUnion.mp d
    have different : e.val ≠ f.val := fun same => cannot (G.src e.val) (C.tree.source_mem _ e.property)
      (same.symm ▸ E.tree.source_mem _ f.property)
    exact Set.disjoint_left.mp (atlas.strips different) he hf

/-- Filter the literal contour in its original order, preserving one
contact per original cross occurrence even at repeated column sites. -/
def qrimColumnContacts (G : MultiGraph V E) (column : V → Bool) (word : List (Dart E)) :
    List {v : V // column v = true} :=
  word.filterMap (fun a => if atColumn : column (G.dartPair a).2 = true then
    some ⟨(G.dartPair a).2, atColumn⟩ else none)

end SymPlGH.TwoSorted
