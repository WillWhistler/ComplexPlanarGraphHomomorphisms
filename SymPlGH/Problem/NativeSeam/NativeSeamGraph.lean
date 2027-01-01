module

public import SymPlGH.Problem.Native.NativeRailPieceAddress
public import SymPlGH.Problem.TwoSorted.TwoSortedOccurrenceNumbering

/-!
# The occurrence graph of a typed native sewing

Each boundary vertex is assigned to its seam. Every other vertex
is private to one original piece. An edge is an original piece
edge occurrence, even when its endpoints have the same addresses
as another occurrence.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (toPlanarHomGraph)
open PlanarHom
open scoped Classical

/-- Actual marked pieces and the common name of each exposed vertex. -/
structure NativeSeamGraph {l r : ℕ} (P : Presentation l r) {C : Type} (Port : C → Type) (Wire : Type) where
  input : C → FieldedInput P
  ports : ∀ c, Port c ↪ ShoreVertices (input c).graph.val
  seam : ∀ c, Port c → Wire
  side : Wire → Bool
  type_agrees : ∀ c p, shoreSide (ports c p) = side (seam c p)

namespace NativeSeamGraph

variable {l r : ℕ} {P : Presentation l r} {C Wire : Type} {Port : C → Type}
    (A : NativeSeamGraph P Port Wire)

/-- The vertices of a coupon. -/
abbrev Local (c : C) := ShoreVertices (A.input c).graph.val
/-- The vertices of a coupon that are not ports. -/
abbrev Private (c : C) := {v : A.Local c // v ∉ Set.range (A.ports c)}
/-- The vertices of the seam graph: wires and private vertices. -/
abbrev Vertex := Wire ⊕ ((c : C) × A.Private c)
/-- The edges of a coupon. -/
abbrev LocalEdge (c : C) := Fin (A.input c).graph.val.edges.length
/-- The edges of the seam graph. -/
abbrev Edge := (c : C) × A.LocalEdge c

/-- The graph of a coupon. -/
def localGraph (c : C) : MultiGraph (A.Local c) (A.LocalEdge c) :=
  toPlanarHomGraph ((A.input c).graph.val.toGraph (Classical.choose (A.input c).graph.property))

/-- The graph map is the quotient on seam vertices and the
inclusion into the piece's own summand on private vertices. -/
def vertex (c : C) : A.Local c → A.Vertex :=
  Sum.elim (Sum.inl ∘ A.seam c) (fun v => .inr ⟨c,v⟩) ∘
    (SymPlGH.orderedPortVertexEquiv (A.ports c)).symm

/-- The vertex of a coupon port is its seam wire. -/
@[simp] theorem vertex_port (c : C) (p : Port c) : A.vertex c (A.ports c p) = .inl (A.seam c p) := by
  unfold vertex
  rw [← SymPlGH.orderedPortVertexEquiv_port,Function.comp_apply,Equiv.symm_apply_apply]
  rfl

/-- A private vertex of a coupon is sent to the private vertex of the seam graph that it names. -/
@[simp] theorem vertex_private (c : C) (p : A.Private c) : A.vertex c p.val = .inr ⟨c,p⟩ := by
  unfold vertex
  have exactPrivate := (SymPlGH.orderedPortVertexEquiv (A.ports c)).symm_apply_apply (.inr p)
  rw [SymPlGH.orderedPortVertexEquiv_private] at exactPrivate
  exact congrArg (fun source : Port c ⊕ A.Private c =>
    (source.elim (Sum.inl ∘ A.seam c) (fun v => .inr ⟨c,v⟩) : A.Vertex)) exactPrivate

/-- The shore of a vertex. -/
def vertexSide : A.Vertex → Bool :=
  Sum.elim A.side (fun p => shoreSide p.2.val)

/-- Every vertex keeps its shore. -/
theorem vertex_side (c : C) (v : A.Local c) : A.vertexSide (A.vertex c v) = shoreSide v := by
  obtain ⟨one|privateV,rfl⟩ := (SymPlGH.orderedPortVertexEquiv (A.ports c)).surjective v
  · rw [SymPlGH.orderedPortVertexEquiv_port,vertex_port]
    exact (A.type_agrees c one).symm
  · rw [SymPlGH.orderedPortVertexEquiv_private,vertex_private]
    rfl

/-- Retain every edge with the two addresses of its original ends. -/
def graph : MultiGraph A.Vertex A.Edge where
  src e := A.vertex e.1 ((A.localGraph e.1).src e.2)
  dst e := A.vertex e.1 ((A.localGraph e.1).dst e.2)

/-- The combined graph remains in the original two-sorted language. -/
def occurrence : ShoreOccurrenceGraph A.Vertex A.Edge where
  graph := A.graph
  side := A.vertexSide
  sourceLeft e := by
    change A.vertexSide (A.vertex e.1 ((A.localGraph e.1).src e.2)) = false
    rw [A.vertex_side]
    rfl
  targetRight e := by
    change A.vertexSide (A.vertex e.1 ((A.localGraph e.1).dst e.2)) = true
    rw [A.vertex_side]
    rfl

/-- If some actual port names each shared wire, the named old
vertices cover the entire assembled graph. -/
theorem vertex_surjective (cover : ∀ w : Wire, ∃ c p, A.seam c p = w) :
    Function.Surjective (fun p : (c : C) × A.Local c => A.vertex p.1 p.2) := by
  rintro (w | ⟨c,v⟩)
  · obtain ⟨c,p,rfl⟩ := cover w
    exact ⟨⟨c,A.ports c p⟩,A.vertex_port c p⟩
  · exact ⟨⟨c,v.val⟩,A.vertex_private c v⟩

variable [Fintype C] [Fintype Wire]

/-- The explicit numbered incidence graph of the native sewing. -/
abbrev numberedGraph : GraphCode := A.occurrence.code

/-- The numbered plane input of a drawn seam graph. -/
def numberedPlaneInput (drawing : MultiGraph.PlaneDrawing A.graph) : PlaneInput :=
  A.occurrence.planeInput drawing

/-- Natural address used by the mark writer on this shore. -/
def address (v : A.Vertex) : ℕ := (A.occurrence.vertexNumber v).elim Fin.val Fin.val

/-- The numbered rail piece of a coupon. -/
def numberedPiece (c : C) : NativeRailPiece :=
  NativeRailPiece.fromPortAddresses (A.input c) (A.ports c)
    (fun p => A.address (.inl (A.seam c p))) (fun p => A.address (.inr ⟨c,p⟩))

/-- The rail address of a local vertex of a numbered coupon piece is the address of its image in
    the seam graph. -/
theorem numberedPiece_address (c : C) (v : A.Local c) :
    NativeRailPiece.vertexAddress (A.input c) (A.ports c)
      (fun p => A.address (.inl (A.seam c p))) (fun p => A.address (.inr ⟨c,p⟩)) v =
      A.address (A.vertex c v) := by
  obtain ⟨port|privateV,rfl⟩ := (SymPlGH.orderedPortVertexEquiv (A.ports c)).surjective v
  · rw [SymPlGH.orderedPortVertexEquiv_port,NativeRailPiece.vertexAddress_port,A.vertex_port]
  · rw [SymPlGH.orderedPortVertexEquiv_private,NativeRailPiece.vertexAddress_private,A.vertex_private]

end NativeSeamGraph
end SymPlGH.TwoSorted
