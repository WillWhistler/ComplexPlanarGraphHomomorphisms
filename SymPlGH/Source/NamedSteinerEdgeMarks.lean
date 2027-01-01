module

public import SymPlGH.Source.NamedSteinerForest

/-!
# Both sides of every kept Steiner edge contain a marked endpoint

The unique kept route between any separating pair of terminals
passes through that edge. The two terminals then lie on opposite
sides of the cut in the kept subtree itself.
-/

@[expose] public section

namespace SymPlGH.Source

open Relation

/-- In the kept Steiner tree each selected edge has a terminal
on both sides after deleting that edge. -/
theorem namedSteinerEdges_marks_on_both_sides {V E : Type*} [Finite E] (source target : E → V)
    {full : Set E} {terminals : Set V} {edge : E}
    (forest : NamedEdgeForest source target full)
    (connects : ∀ a ∈ terminals, ∀ b ∈ terminals, NamedEdgeConnected source target full a b)
    (kept : edge ∈ namedSteinerEdges source target full terminals) :
    let rest := namedSteinerEdges source target full terminals \ {edge}
    (∃ a ∈ terminals, NamedEdgeConnected source target rest (source edge) a) ∧
    (∃ b ∈ terminals, NamedEdgeConnected source target rest (target edge) b) := by
  let used := namedSteinerEdges source target full terminals
  let rest := used \ {edge}
  have required := kept
  obtain ⟨_,a,inA,b,inB,separates⟩ := required
  have route := namedSteinerEdges_connect source target forest connects a inA b inB
  have restore : insert edge rest = used := by rw [Set.insert_sdiff_singleton,Set.insert_eq_of_mem kept]
  change NamedEdgeConnected source target used a b at route
  rw [← restore,namedEdgeConnected_insert] at route
  rcases route with impossible | ⟨first,last⟩ | ⟨first,last⟩
  · exact False.elim (separates (namedEdgeConnected_mono _ _
      (Set.sdiff_subset_sdiff_left (namedSteinerEdges_subset _ _ _ _)) _ _ impossible))
  · exact ⟨⟨a,inA,EqvGen.symm _ _ first⟩,⟨b,inB,last⟩⟩
  · exact ⟨⟨b,inB,last⟩,⟨a,inA,EqvGen.symm _ _ first⟩⟩

end SymPlGH.Source
