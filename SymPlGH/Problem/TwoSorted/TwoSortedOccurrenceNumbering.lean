module

public import SymPlGH.Problem.Binary.BinaryLeftOpenResidue
public import SymPlGH.Problem.Ordered.OrderedRootedAttachment
public import SymPlGH.Problem.TwoSorted.TwoSortedDegreeBoundaryMoments
public import PlanarHom.PlanarStretchDegree

/-!
# Number a typed incidence graph by its two shores

Finite vertex and edge names become the two shore numbers and a
literal edge list. All incidences, their degrees, and the ordered
boundary are retained.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (toPlanarHomGraph)
open PlanarHom PlanarHom.MultiGraph
open scoped Classical

/-- A finite occurrence graph with edges oriented left to right. -/
structure ShoreOccurrenceGraph (V E : Type) where
  graph : PlanarHom.MultiGraph V E
  side : V → Bool
  sourceLeft : ∀ e, side (graph.src e) = false
  targetRight : ∀ e, side (graph.dst e) = true

namespace ShoreOccurrenceGraph

variable {V E : Type} [Fintype V] (G : ShoreOccurrenceGraph V E)

/-- The left vertices of a shore occurrence graph. -/
abbrev Left := {v : V // G.side v = false}
/-- The right vertices of a shore occurrence graph. -/
abbrev Right := {v : V // G.side v = true}

/-- A numbering of the left vertices. -/
def leftNumber : G.Left ≃ Fin (Fintype.card G.Left) := Fintype.equivFin _
/-- A numbering of the right vertices. -/
def rightNumber : G.Right ≃ Fin (Fintype.card G.Right) := Fintype.equivFin _

def rightComplement : {v : V // ¬ G.side v = false} ≃ G.Right :=
  Equiv.subtypeEquivRight (fun v => by cases G.side v <;> simp)

/-- The numbering of all vertices by shore. -/
def vertexNumber : V ≃ Fin (Fintype.card G.Left) ⊕ Fin (Fintype.card G.Right) :=
  (Equiv.sumCompl (fun v : V => G.side v = false)).symm.trans
    (G.leftNumber.sumCongr (G.rightComplement.trans G.rightNumber))

/-- A left vertex is numbered by its left number. -/
@[simp] theorem vertexNumber_left (v : G.Left) : G.vertexNumber v.val = .inl (G.leftNumber v) := by
  apply G.vertexNumber.symm.injective
  rw [Equiv.symm_apply_apply]
  change v.val = (G.leftNumber.symm (G.leftNumber v)).val
  rw [Equiv.symm_apply_apply]

/-- A right vertex is numbered by its right number. -/
@[simp] theorem vertexNumber_right (v : G.Right) : G.vertexNumber v.val = .inr (G.rightNumber v) := by
  apply G.vertexNumber.symm.injective
  rw [Equiv.symm_apply_apply]
  change v.val = (G.rightComplement.symm (G.rightNumber.symm (G.rightNumber v))).val
  rw [Equiv.symm_apply_apply]
  rfl

/-- The number of a vertex is on its side. -/
theorem vertexNumber_side (v : V) : shoreSide (G.vertexNumber v) = G.side v := by
  cases eq : G.side v
  · exact congrArg shoreSide (G.vertexNumber_left ⟨v,eq⟩)
  · exact congrArg shoreSide (G.vertexNumber_right ⟨v,eq⟩)

variable [Fintype E]

def numberedEnds (e : E) : ℕ × ℕ :=
  ((G.leftNumber ⟨G.graph.src e,G.sourceLeft e⟩).val,
    (G.rightNumber ⟨G.graph.dst e,G.targetRight e⟩).val)

/-- The two-sorted graph code of a shore occurrence graph. -/
abbrev code : GraphCode where
  leftVertices := Fintype.card G.Left
  rightVertices := Fintype.card G.Right
  edges := List.ofFn (G.numberedEnds ∘ (Fintype.equivFin E).symm)

/-- The occurrence numbering code is valid. -/
theorem code_valid : G.code.Valid := by
  intro e
  let f := (Fintype.equivFin E).symm (Fin.cast List.length_ofFn e)
  have ends : G.code.edges.get e = G.numberedEnds f := by
    change (List.ofFn (G.numberedEnds ∘ (Fintype.equivFin E).symm)).get e = _
    rw [List.get_ofFn]
    rfl
  rw [ends]
  exact ⟨(G.leftNumber ⟨G.graph.src f,G.sourceLeft f⟩).isLt,
    (G.rightNumber ⟨G.graph.dst f,G.targetRight f⟩).isLt⟩

/-- The numbering of the edges by the edges of the code. -/
def edgeNumber : E ≃ Fin G.code.edges.length :=
  (Fintype.equivFin E).trans (finCongr List.length_ofFn.symm)

/-- The edge of the code at the number of `e` has the numbered ends of `e`. -/
theorem get_edgeNumber (e : E) : G.code.edges.get (G.edgeNumber e) = G.numberedEnds e := by
  change (List.ofFn (G.numberedEnds ∘ (Fintype.equivFin E).symm)).get (G.edgeNumber e) = _
  rw [List.get_ofFn]
  change G.numberedEnds ((Fintype.equivFin E).symm (Fin.cast List.length_ofFn (G.edgeNumber e))) =
    G.numberedEnds e
  have same : Fin.cast List.length_ofFn (G.edgeNumber e) = Fintype.equivFin E e := Fin.ext rfl
  rw [same,Equiv.symm_apply_apply]

/-- The shore occurrence graph is isomorphic to the graph of its code. -/
def numbering : IncidenceEquiv G.graph (toPlanarHomGraph (G.code.toGraph G.code_valid)) where
  vertex := G.vertexNumber
  edge := G.edgeNumber
  src_eq := by
    intro e
    rw [G.vertexNumber_left ⟨G.graph.src e,G.sourceLeft e⟩]
    change Sum.inl ⟨(G.code.edges.get (G.edgeNumber e)).1, (G.code_valid (G.edgeNumber e)).1⟩ =
      Sum.inl (G.leftNumber ⟨G.graph.src e,G.sourceLeft e⟩)
    apply congrArg Sum.inl
    apply Fin.ext
    exact congrArg Prod.fst (G.get_edgeNumber e)
  dst_eq := by
    intro e
    rw [G.vertexNumber_right ⟨G.graph.dst e,G.targetRight e⟩]
    change Sum.inr ⟨(G.code.edges.get (G.edgeNumber e)).2, (G.code_valid (G.edgeNumber e)).2⟩ =
      Sum.inr (G.rightNumber ⟨G.graph.dst e,G.targetRight e⟩)
    apply congrArg Sum.inr
    apply Fin.ext
    exact congrArg Prod.snd (G.get_edgeNumber e)

/-- The code of a drawn shore occurrence graph as a plane input. -/
def planeInput (drawing : PlaneDrawing G.graph) : PlaneInput :=
  ⟨G.code,⟨G.code_valid,PlanarCounting.Statement.fromPlanarHomGraph_isPlane
    (G.numbering.planar_iff.mp ⟨drawing⟩)⟩⟩

/-- The ports numbered as vertices of the code. -/
def portNumber {n : ℕ} (ports : Fin n ↪ V) : Fin n ↪ ShoreVertices G.code :=
  ports.trans G.vertexNumber.toEmbedding

/-- The same ordered drawing is a valid numbered boundary. -/
theorem planeInput_ordered {n : ℕ} {ports : Fin n ↪ V}
    (D : OrderedPortDrawing G.graph ports) :
    (G.planeInput D.drawing).HasOrderedBoundary (G.portNumber ports) := by
  let moved := D.transport G.numbering
  exact ⟨moved.drawing,moved.nonnegative,moved.curves,moved.axis,moved.order⟩

/-- Numbering preserves vertex degrees. -/
theorem vertexDegree_numbered (v : V) :
    TwinPhaseCompletionData.boundaryVertexDegree G.code (G.vertexNumber v) = G.graph.degree v := by
  rw [← G.numbering.degree_eq]
  change TwinPhaseCompletionData.boundaryVertexDegree G.code (G.vertexNumber v) =
    (toPlanarHomGraph (G.code.toGraph G.code_valid)).degree (G.vertexNumber v)
  cases read : G.vertexNumber v with
  | inl a =>
    exact G.code.leftDegree_eq_multigraphDegree G.code_valid a
  | inr b =>
    exact G.code.rightDegree_eq_multigraphDegree G.code_valid b

end ShoreOccurrenceGraph
end SymPlGH.TwoSorted
