module

public import SymPlGH.Problem.Selected.SelectedOccurrencePaths
public import PlanarHom.PlanarityLRRealizationGermPieces
public import SymPlGH.Problem.Selected.SelectedDrawingSupport
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# Closed changes of the actual selected track carrier

A change of selected subgraph keeps the original drawing. The
closure of its lost portion consists of the lost occurrences,
their endpoints, and any additional lost isolated vertices.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

variable {V E : Type} {G : MultiGraph V E}

namespace SelectedSubgraph

/-- Union of two selected subgraphs on the same literal carrier. -/
def union (S T : SelectedSubgraph G) : SelectedSubgraph G where
  vertices := S.vertices ∪ T.vertices
  edges := S.edges ∪ T.edges
  source_mem e := fun h => h.elim (fun used => Or.inl (S.source_mem e used)) (fun used => Or.inr (T.source_mem e used))
  target_mem e := fun h => h.elim (fun used => Or.inl (S.target_mem e used)) (fun used => Or.inr (T.target_mem e used))

/-- Intersection keeps original edges and original sites, including
an isolated common site where two other tracks meet. -/
def intersection (S T : SelectedSubgraph G) : SelectedSubgraph G where
  vertices := S.vertices ∩ T.vertices
  edges := S.edges ∩ T.edges
  source_mem e := fun h => ⟨S.source_mem e h.1,T.source_mem e h.2⟩
  target_mem e := fun h => ⟨S.target_mem e h.1,T.target_mem e h.2⟩

/-- Keep the endpoints of every removed occurrence when taking the
closure of the lost portion. -/
def closedDifference (S T : SelectedSubgraph G) : SelectedSubgraph G where
  vertices := (S.vertices \ T.vertices) ∪ {v | ∃ e ∈ S.edges \ T.edges, G.src e = v ∨ G.dst e = v}
  edges := S.edges \ T.edges
  source_mem e h := Or.inr ⟨e,h,Or.inl rfl⟩
  target_mem e h := Or.inr ⟨e,h,Or.inr rfl⟩

/-- Old and new changes together with the specified shared paths. -/
def redex (S T shared : SelectedSubgraph G) : SelectedSubgraph G :=
  ((S.closedDifference T).union (T.closedDifference S)).union shared

end SelectedSubgraph

namespace PlaneDrawing

variable (D : PlaneDrawing G)

end PlaneDrawing
end PlanarHom.MultiGraph
