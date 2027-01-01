module

public import SymPlGH.Problem.PlaneOccurrenceArc
public import Schoenflies.Concatenate
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import PlanarHom.PlaneDrawingSelectedSubgraphGeometry
public import PlanarHom.PlanarEdgeOperations
public import Mathlib.Data.FunLike.Fintype

/-!
# Simple paths inside a drawn selection of occurrences

A selected path keeps the available original edge labels. When
a path endpoint has only one incident selected edge, the complete
curve of that edge belongs to the path's geometric trace.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

variable {V E : Type} {G : MultiGraph V E}

namespace SelectedSubgraph

variable (S : SelectedSubgraph G)

private abbrev Site := {x // x ∈ S.vertices}

private def adjacent : Site S → Site S → Prop :=
  fun a b => a ≠ b ∧ ∃ e ∈ S.edges,
    (G.src e = a.val ∧ G.dst e = b.val) ∨ (G.dst e = a.val ∧ G.src e = b.val)

private def simpleGraph : SimpleGraph (Site S) where
  Adj := adjacent S
  symm := ⟨fun _ _ ⟨distinct,e,used,ends⟩ =>
    ⟨distinct.symm,e,used,ends.elim (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩)⟩⟩
  loopless := ⟨fun _ adjacent => adjacent.1 rfl⟩

private def occurrence {a b : Site S} (h : (simpleGraph S).Adj a b) : E :=
  Classical.choose h.2

end SelectedSubgraph

namespace PlaneDrawing

open SelectedSubgraph

variable (D : PlaneDrawing G) (S : SelectedSubgraph G)

end PlaneDrawing

end PlanarHom.MultiGraph
