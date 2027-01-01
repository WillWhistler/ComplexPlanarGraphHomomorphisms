module

public import SymPlGH.Problem.TwoSorted.TwoSortedNumberedOpenRead
public import SymPlGH.Problem.TwoSorted.TwoSortedBoundaryDrawingBridge
public import SymPlGH.Problem.Actual.ActualBoundaryGrams
public import PlanarHom.TwoTerminalParallelStrip

/-!
# A strip drawing for an ordered marked binary

Only the two exposed vertices are identified in a parallel join.
The private vertices and all edge occurrences retain their names
until the joined graph is numbered by its shores.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (toPlanarHomGraph)
open PlanarHom PlanarHom.MultiGraph
open scoped Classical

/-- The false terminal is first and the true terminal is second. -/
def binaryStripPorts (V : Type) : Fin 2 ↪ Bool ⊕ V :=
  ⟨fun i => .inl (finTwoEquiv i), fun _ _ same => finTwoEquiv.injective (Sum.inl.inj same)⟩

def MarkedBinaryStrip.rise : C(Plane, Plane) where
  toFun p := (p.1, p.2 + p.1 * (1 - p.1))
  continuous_toFun := by fun_prop
open MarkedBinaryStrip

theorem MarkedBinaryStrip.rise_injective : Function.Injective rise := by
  intro p q eq
  have first := congrArg Prod.fst eq
  have second := congrArg Prod.snd eq
  change p.1 = q.1 at first
  change p.2 + p.1 * (1 - p.1) = q.2 + q.1 * (1 - q.1) at second
  rw [first] at second
  exact Prod.ext first (add_right_cancel second)

/-- Raising a strip by `x(1-x)` keeps both ordered terminals and
puts all edge interiors strictly above the axis. -/
def binaryStripOrderedDrawing {V E : Type} {G : TwoTerminal V E}
    (D : TwoTerminal.StripDrawing G) : OrderedPortDrawing G (binaryStripPorts V) := by
  let image := HardcoreLogicGadgets.mapPlaneDrawing D.toPlaneDrawing rise rise_injective
  have first : image.point (binaryStripPorts V 0) = (0, 0) := by
    change rise (TwoTerminal.StripDrawing.squareInPlane (D.point (.inl false))) = _
    rw [D.left]
    norm_num [rise, TwoTerminal.StripDrawing.squareInPlane]
  have second : image.point (binaryStripPorts V 1) = (1, 0) := by
    change rise (TwoTerminal.StripDrawing.squareInPlane (D.point (.inl true))) = _
    rw [D.right]
    norm_num [rise, TwoTerminal.StripDrawing.squareInPlane]
  refine ⟨image, ?_, ?_, ?_, ?_⟩
  · intro v
    change 0 ≤ ((D.point v).2 : ℝ) + (D.point v).1 * (1 - (D.point v).1)
    exact add_nonneg (D.point v).2.property.1
      (mul_nonneg (D.point v).1.property.1 (sub_nonneg.mpr (D.point v).1.property.2))
  · intro e t ht
    change 0 < ((D.curve e t).2 : ℝ) + (D.curve e t).1 * (1 - (D.curve e t).1)
    have inside := D.curve_inside e t ht
    exact add_pos_of_nonneg_of_pos (D.curve e t).2.property.1
      (mul_pos inside.1 (sub_pos.mpr inside.2))
  · intro i
    fin_cases i
    · exact congrArg Prod.snd first
    · exact congrArg Prod.snd second
  · intro i j h
    have both : i = 0 ∧ j = 1 := by fin_cases i <;> fin_cases j <;> simp_all
    obtain ⟨rfl, rfl⟩ := both
    change (image.point (binaryStripPorts V 0)).1 < (image.point (binaryStripPorts V 1)).1
    rw [first, second]
    norm_num

namespace ResidueBoundaryGadget

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {word : Fin 2 → Bool}
  (G : ResidueBoundaryGadget R word)

/-- The private vertices of a strip. -/
abbrev StripPrivate := {v : ShoreVertices G.input.graph.val // v ∉ Set.range G.ports}

/-- Use strip terminal names for the port summand. -/
def stripVertex : Bool ⊕ G.StripPrivate ≃ ShoreVertices G.input.graph.val :=
  (finTwoEquiv.symm.sumCongr (Equiv.refl _)).trans (orderedPortVertexEquiv G.ports)

/-- The strip vertex of a port is the gadget port. -/
@[simp] theorem stripVertex_port (i : Fin 2) : G.stripVertex (binaryStripPorts _ i) = G.ports i := by
  change G.ports (finTwoEquiv.symm (finTwoEquiv i)) = G.ports i
  rw [Equiv.symm_apply_apply]

/-- The strip vertex of a private vertex is the vertex. -/
@[simp] theorem stripVertex_private (v : G.StripPrivate) : G.stripVertex (.inr v) = v.val := rfl

/-- The original occurrence graph with its two ports named first. -/
def stripGraph : TwoTerminal G.StripPrivate (Fin G.input.graph.val.edges.length) :=
  (toPlanarHomGraph (G.input.graph.val.toGraph (Classical.choose G.input.graph.property))).reindex
    G.stripVertex.symm (Equiv.refl _)

/-- The incidence equivalence of the strip graph. -/
def stripIncidence : IncidenceEquiv G.stripGraph
    (toPlanarHomGraph (G.input.graph.val.toGraph (Classical.choose G.input.graph.property))) :=
  ((toPlanarHomGraph (G.input.graph.val.toGraph (Classical.choose G.input.graph.property))).reindexEquiv
    G.stripVertex.symm (Equiv.refl _)).symm

/-- The strip graph has a strip drawing. -/
theorem stripGraph_exists_drawing : Nonempty (TwoTerminal.StripDrawing G.stripGraph) := by
  let H := graphWithOrderedPorts G.input.graph G.ports
  obtain ⟨D⟩ := exists_graphWithOrderedPorts_drawing G.input.graph G.ports G.ordered
  let index := finTwoEquiv.sumCongr (Equiv.refl G.StripPrivate)
  let e : IncidenceEquiv H G.stripGraph := H.reindexEquiv index (Equiv.refl _)
  let picture := D.drawing.transport e
  refine TwoTerminal.PlanarEdgeGadget.exists_stripDrawing ⟨picture, ?_⟩
  refine picture.outerCofacial_of_upperHalfPlane ?_ (.inl false) (.inl true)
    (D.boundaryAxis 0) (D.boundaryAxis 1)
  intro p hp
  exact D.support_nonnegative (by simpa only [picture, PlaneDrawing.support_transport] using hp)

/-- The shore of a strip vertex. -/
def stripSide (v : Bool ⊕ G.StripPrivate) : Bool := shoreSide (G.stripVertex v)

/-- The side of a strip port is its colour. -/
@[simp] theorem stripSide_port (i : Fin 2) : G.stripSide (binaryStripPorts _ i) = word i := by
  rw [stripSide, stripVertex_port, G.typed]

/-- Every edge of the strip graph starts on the left side. -/
theorem stripSide_source (e : (Fin G.input.graph.val.edges.length)) : G.stripSide (G.stripGraph.src e) = false := by
  change shoreSide (G.stripIncidence.vertex (G.stripGraph.src e)) = false
  rw [← G.stripIncidence.src_eq]
  rfl

/-- Every edge of the strip graph ends on the right side. -/
theorem stripSide_target (e : (Fin G.input.graph.val.edges.length)) : G.stripSide (G.stripGraph.dst e) = true := by
  change shoreSide (G.stripIncidence.vertex (G.stripGraph.dst e)) = true
  rw [← G.stripIncidence.dst_eq]
  rfl

/-- The degree of a strip vertex in the strip graph is the boundary degree of the corresponding
    vertex of the input graph. -/
theorem strip_degree (v : Bool ⊕ G.StripPrivate) :
    G.stripGraph.degree v = TwinPhaseCompletionData.boundaryVertexDegree G.input.graph.val (G.stripVertex v) := by
  rw [← G.stripIncidence.degree_eq]
  change (toPlanarHomGraph (G.input.graph.val.toGraph (Classical.choose G.input.graph.property))).degree
    (G.stripVertex v) = _
  rcases atVertex : G.stripVertex v with i | j
  · exact (G.input.graph.val.leftDegree_eq_multigraphDegree (Classical.choose G.input.graph.property) i).symm
  · exact (G.input.graph.val.rightDegree_eq_multigraphDegree (Classical.choose G.input.graph.property) j).symm

/-- The named physical vertices keep their original field words. -/
def stripLeftRows (v : Bool ⊕ G.StripPrivate) : List (Fin P.leftFields.length) :=
  Sum.elim G.input.leftMarks (fun _ => []) (G.stripVertex v)

/-- The right rows of a strip vertex. -/
def stripRightRows (v : Bool ⊕ G.StripPrivate) : List (Fin P.rightFields.length) :=
  Sum.elim (fun _ => []) G.input.rightMarks (G.stripVertex v)

end ResidueBoundaryGadget
end SymPlGH.TwoSorted
