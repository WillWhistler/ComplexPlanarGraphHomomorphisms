module

public import SymPlGH.Problem.Native.NativeRailPlacedPiece
public import SymPlGH.Problem.Ordered.OrderedGraphDrawing
public import SymPlGH.Problem.Local.LocalPeriodBoundaryRays

/-!
# Address the ports and private vertices of a native piece

A boundary name gives its shared rail address. All complementary
vertices receive their own supplied private addresses. The old
vertex enumeration then prints the original edge and mark rows.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeRailPiece

open SymPlGH

variable {l r : ℕ} {P : Presentation l r} {Port : Type}
variable (piece : FieldedInput P) (port : Port ↪ ShoreVertices piece.graph.val)
variable (rail : Port → ℕ) (privateVertex : {v : ShoreVertices piece.graph.val // v ∉ Set.range port} → ℕ)

/-- Read the address from the marked piece itself, partitioned
by its original ordered ports. -/
def vertexAddress : ShoreVertices piece.graph.val → ℕ :=
  Sum.elim rail privateVertex ∘ (SymPlGH.orderedPortVertexEquiv port).symm

/-- The address of a port vertex is its rail address. -/
theorem vertexAddress_port (i : Port) :
    vertexAddress piece port rail privateVertex (port i) = rail i := by
  unfold vertexAddress
  rw [← SymPlGH.orderedPortVertexEquiv_port,Function.comp_apply,Equiv.symm_apply_apply]
  rfl

/-- A private vertex of a rail piece has the private address assigned to it. -/
theorem vertexAddress_private (p : {v : ShoreVertices piece.graph.val // v ∉ Set.range port}) :
    vertexAddress piece port rail privateVertex p.val = privateVertex p := by
  unfold vertexAddress
  have read := (SymPlGH.orderedPortVertexEquiv port).symm_apply_apply (.inr p)
  rw [SymPlGH.orderedPortVertexEquiv_private] at read
  exact congrArg (Sum.elim rail privateVertex) read

/-- Use the actual source graph and its complete original mark
rows, changing only the vertex addresses for the closed roster. -/
def fromPortAddresses : NativeRailPiece :=
  ofFielded P ((List.ofFn (vertexAddress piece port rail privateVertex ∘ Sum.inl),
    List.ofFn (vertexAddress piece port rail privateVertex ∘ Sum.inr)),piece)

/-- The edge rows written from port addresses list, for each edge of the piece, the addresses of
    its left and right endpoints. -/
theorem fromPortAddresses_edgeRows :
    (fromPortAddresses piece port rail privateVertex).edgeRows =
      List.ofFn fun e : Fin piece.graph.val.edges.length =>
        let valid := Classical.choose piece.graph.property
        (vertexAddress piece port rail privateVertex (.inl ⟨(piece.graph.val.edges.get e).1,(valid e).1⟩),
          vertexAddress piece port rail privateVertex (.inr ⟨(piece.graph.val.edges.get e).2,(valid e).2⟩)) :=
  edgeRows_ofFielded P piece _ _

end SymPlGH.TwoSorted.NativeRailPiece
