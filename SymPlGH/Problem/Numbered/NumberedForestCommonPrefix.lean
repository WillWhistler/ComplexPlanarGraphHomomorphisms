module

public import SymPlGH.Problem.Numbered.NumberedForestPathOverlap
public import SymPlGH.Problem.Selected.SelectedTrackRedex

/-!
# The exact common initial path in an original forest

The last shared site determines the common prefix. Uniqueness
of its original edge names implies equality of the vertex and
edge selections up to that site.
-/

@[expose] public section

namespace PlanarHom.MultiGraph.NumberedOccurrencePath

open Set Kasteleyn SymPlGH.Source

variable {V E : Type} {G : MultiGraph V E} {n m : ℕ}

/-- The literal vertices and edges followed by the numbered path. -/
def selection (P : NumberedOccurrencePath G n) : SelectedSubgraph G where
  vertices := range P.vertex
  edges := range fun i => (P.step i).1
  source_mem e := by
    rintro ⟨i,rfl⟩
    rcases P.step_endpoint i (Or.inl rfl) with first | last
    · exact ⟨i.castSucc,first⟩
    · exact ⟨i.succ,last⟩
  target_mem e := by
    rintro ⟨i,rfl⟩
    rcases P.step_endpoint i (Or.inr rfl) with first | last
    · exact ⟨i.castSucc,first⟩
    · exact ⟨i.succ,last⟩

end PlanarHom.MultiGraph.NumberedOccurrencePath
