module

public import SymPlGH.Problem.PlaneOccurrenceArc
public import SymPlGH.Problem.Body.BodyResidualEdgeCores
public import SymPlGH.Problem.Ribbon.RibbonCapContacts

/-!
# Literal retained leads from the selected forest to the body rim

A directed retained occurrence begins at the selected cut and
uses the original edge core followed by its opposite terminal arm.
Its far vertex contributes no disk to the selected forest.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set Kasteleyn unitInterval RibbonDrawing

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
variable {U : V → Set Plane} {R : E → Set Plane}
variable (C : ∀ v, ExactDrawingVertexDisk D v (U v))
variable (S : ∀ e, ExactDrawingEdgeStrip C e (R e))

/-- The literal original contact at the outgoing end of a dart. -/
abbrev originalDartCutPoint (d : Dart E) : Plane :=
  D.dartPath d ((C (G.dartPair d).1).cut ⟨d,rfl⟩)

private def orientedCore : ∀ d : Dart E,
    Path (originalDartCutPoint C d) (originalDartCutPoint C (d.1,!d.2))
  | (e,true) => edgeCorePath C e
  | (e,false) => (edgeCorePath C e).symm

private theorem terminalDisk_disjoint_selected (T : SelectedSubgraph G)
    (verticesApart : Pairwise fun v w => Disjoint (C v).disk (C w).disk)
    {v : V} (absent : v ∉ T.vertices) :
    Disjoint (C v).disk (selectedRibbon C S T) := by
  apply Set.disjoint_left.mpr
  rintro z own (atVertex | atStrip)
  · obtain ⟨w,other⟩ := mem_iUnion.mp atVertex
    exact Set.disjoint_left.mp (verticesApart (fun same : v = w.val => absent (same ▸ w.property))) own other
  · obtain ⟨f,atBand⟩ := mem_iUnion.mp atStrip
    have together : z ∈ ⋃ a : {a : Bool // (G.dartPair (f.val,a)).1 = v}, range ((S f.val).capArc a.val) :=
      ((S f.val).closedStrip_inter_vertexDisk v).subset ⟨atBand,own⟩
    obtain ⟨⟨side,atEnd⟩,_⟩ := mem_iUnion.mp together
    apply absent
    cases side
    · exact atEnd ▸ T.target_mem f.val f.property
    · exact atEnd ▸ T.source_mem f.val f.property

private theorem terminalArm_mem_disk (d : Dart E) (t : I) :
    (C (G.dartPair d).1).armPath ⟨d,rfl⟩ t ∈ (C (G.dartPair d).1).disk := by
  by_cases final : t = 1
  · subst t
    rw [Path.target]
    exact (homeomorphicClosedDisk_isCompact _).isClosed.closure_subset ((C (G.dartPair d).1).cut_on_frontier ⟨d,rfl⟩).1
  · exact interior_subset ((C (G.dartPair d).1).properStar.inside ⟨d,rfl⟩ t (lt_of_le_of_ne le_top final))

end PlanarHom.MultiGraph.PlaneDrawing
