module

public import SymPlGH.Bridge.Challenge.ChallengeVertex

/-!
# Vertex colourings and uniform incidence colourings

Each edge label occurs once among a side's ordered ports. If every row
has at least one port, a colouring of edge labels that is constant
within each row is equivalent to one colour per row. This is the
incidence bookkeeping used by spin-model Holant reductions.
-/

@[expose] public section

namespace SymPlGH

open SymPlGH.Statement
open SymPlGH.Bridge
open scoped Classical

variable {α : Type*} {e : ℕ}

/-- Give an edge the colour of the unique vertex row containing its
left incidence port. -/
def edgeColourOfVertices
    (rows : List (Row e))
    (hcount : ∀ edge : Fin e, (sidePorts rows).count edge = 1)
    (vertexColour : Fin rows.length → α) :
    Fin e → α :=
  fun edge => vertexColour
    (((sidePortEquiv rows hcount).symm edge).1)

/-- The edge colour at a port is the vertex colour. -/
theorem edgeColourOfVertices_at_port
    (rows : List (Row e))
    (hcount : ∀ edge : Fin e, (sidePorts rows).count edge = 1)
    (vertexColour : Fin rows.length → α)
    (row : Fin rows.length)
    (port : Fin (rows.get row).ports.length) :
    edgeColourOfVertices rows hcount vertexColour
        ((rows.get row).ports.get port) =
      vertexColour row := by
  have hposition :
      (sidePortEquiv rows hcount).symm
        ((rows.get row).ports.get port) =
      (⟨row, port⟩ : RowPort rows) := by
    exact Equiv.symm_apply_apply (sidePortEquiv rows hcount)
      ⟨row, port⟩
  unfold edgeColourOfVertices
  rw [hposition]

/-- Read one colour from the first port of each nonempty row. -/
def vertexColourOfEdges
    (rows : List (Row e))
    (hnonempty : ∀ row : Fin rows.length,
      0 < (rows.get row).ports.length)
    (assignment : Fin e → α) :
    Fin rows.length → α :=
  fun row => assignment
    ((rows.get row).ports.get ⟨0, hnonempty row⟩)

/-- Passing from vertex to edge colours and back recovers the vertex colours. -/
@[simp] theorem vertexColourOfEdges_edgeColourOfVertices
    (rows : List (Row e))
    (hcount : ∀ edge : Fin e, (sidePorts rows).count edge = 1)
    (hnonempty : ∀ row : Fin rows.length,
      0 < (rows.get row).ports.length)
    (vertexColour : Fin rows.length → α) :
    vertexColourOfEdges rows hnonempty
      (edgeColourOfVertices rows hcount vertexColour) =
      vertexColour := by
  funext row
  exact edgeColourOfVertices_at_port rows hcount
    vertexColour row ⟨0, hnonempty row⟩

end SymPlGH
