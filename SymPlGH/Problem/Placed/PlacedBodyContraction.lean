module

public import SymPlGH.Problem.RedexAttachmentPortRoster
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# The direct finite read of an opened old body

Each local table keeps its literal incident occurrence names.
Chosen edges use one coordinate at their two ends, in paired
dual coordinates. Every other directed end remains a separate
boundary label, even when both ends of its edge are present.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set Kasteleyn
open scoped Classical BigOperators

variable {V E B K : Type*} (G : MultiGraph V E)

/-- The actual owner of a named local tensor position. -/
def bodyPortOwner (boundaryOwner : B → V) : Dart E ⊕ B → V :=
  Sum.elim (fun a => (G.dartPair a).1) boundaryOwner

/-- A free port is at a selected site and its occurrence has not
been closed. An exterior lead is never among the closed edges. -/
def BodyOpenPort (boundaryOwner : B → V) (S : SelectedSubgraph G) (p : Dart E ⊕ B) : Prop :=
  G.bodyPortOwner boundaryOwner p ∈ S.vertices ∧
    p.elim (fun a => a.1 ∉ S.edges) (fun _ => True)

/-- A choice of coordinates on the actual local tensors. Both
ends of each old edge share the finite index of its given dual
pair. The basis is used only to read the original tensors. -/
structure PlacedBodyCoordinates where
  boundaryOwner : B → V
  edgeIndex : E → Type
  boundaryIndex : B → Type
  edgeFinite : ∀ e, Fintype (edgeIndex e)
  tensor : ∀ v, (∀ p : {p : Dart E ⊕ B // G.bodyPortOwner boundaryOwner p = v},
    p.val.elim (edgeIndex ∘ Prod.fst) boundaryIndex) → K

namespace PlacedBodyCoordinates

variable {G} (F : PlacedBodyCoordinates (B := B) (K := K) G)

/-- The index type at an opened port: the edge index of a dart, or the boundary index of a boundary
    port. -/
abbrev portIndex (p : Dart E ⊕ B) : Type :=
  p.elim (F.edgeIndex ∘ Prod.fst) F.boundaryIndex

/-- An assignment of edge indices to the selected edges. -/
abbrev ClosedAssignment (S : SelectedSubgraph G) :=
  ∀ e : S.edges, F.edgeIndex e.val

/-- An assignment of indices to the open ports of the selected subgraph. -/
abbrev OpenAssignment (S : SelectedSubgraph G) :=
  ∀ p : {p : Dart E ⊕ B // G.BodyOpenPort F.boundaryOwner S p}, F.portIndex p.val

/-- Read a local table from the original closed and open addresses. -/
def siteAssignment (S : SelectedSubgraph G) (v : S.vertices)
    (closed : F.ClosedAssignment S) (pins : F.OpenAssignment S) :
    ∀ p : {p : Dart E ⊕ B // G.bodyPortOwner F.boundaryOwner p = v.val}, F.portIndex p.val
  | ⟨.inl a, owned⟩ =>
    if present : a.1 ∈ S.edges then
      closed ⟨a.1,present⟩
    else
      pins ⟨.inl a,⟨owned.symm ▸ v.property,present⟩⟩
  | ⟨.inr b, owned⟩ => pins ⟨.inr b,⟨owned.symm ▸ v.property,trivial⟩⟩

/-- The product of the placed owner entries for one assignment. -/
def assignmentWeight [CommMonoid K] [Finite V] (S : SelectedSubgraph G)
    (closed : F.ClosedAssignment S) (pins : F.OpenAssignment S) : K :=
  let _ : Fintype S.vertices := Fintype.ofFinite S.vertices
  ∏ v : S.vertices, F.tensor v.val (F.siteAssignment S v closed pins)

end PlacedBodyCoordinates
end PlanarHom.MultiGraph
