module

public import SymPlGH.Problem.Rooted.RootedTrackExtension
public import SymPlGH.Problem.Measured.MeasuredRedexPorts

/-!
# Literal change in the departing ports after one attachment

The new edge leaves the boundary wherever it had occurred.
The new vertex contributes its original departing common darts.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.SelectedSubgraph

open Set Kasteleyn

variable {V E : Type} {G : MultiGraph V E}

/-- Attaching an edge at its old tail adds exactly the new head
to the selected vertex set. -/
theorem attachOccurrence_vertices_at_head (S : SelectedSubgraph G) (a : Dart E)
    (used : (G.dartPair a).1 ∈ S.vertices) :
    (S.attachOccurrence a.1).vertices = S.vertices ∪ {(G.dartPair a).2} := by
  rcases a with ⟨e,forward⟩
  cases forward <;> ext z <;>
    simp only [attachOccurrence,mem_insert_iff,mem_union,mem_singleton_iff] <;>
    constructor
  · rintro (rfl | rfl | h)
    · exact Or.inr rfl
    · exact Or.inl used
    · exact Or.inl h
  · rintro (h | rfl)
    · exact Or.inr (Or.inr h)
    · exact Or.inl rfl
  · rintro (rfl | rfl | h)
    · exact Or.inl used
    · exact Or.inr rfl
    · exact Or.inl h
  · rintro (h | rfl)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl rfl)

end PlanarHom.MultiGraph.SelectedSubgraph
