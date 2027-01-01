module

public import SymPlGH.Paper.Example.Euler

/-!
# Lemma 8.3(i)

A plane bipartite graph with at least one vertex and no two parallel edges has
a vertex of degree less than four. A vertex of degree below two already has
degree below four; otherwise every degree is at least two, and Euler's formula
applies (`exists_degree_lt_four`).
-/

@[expose] public section

namespace SymPlGH.Paper.Example

open PlanarCounting.Statement

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- **Lemma 8.3(i).** A plane bipartite graph with at least one vertex and no
two parallel edges has a vertex of degree less than four. -/
theorem exists_degree_lt_four_of_noParallel [Nonempty V] {G : MultiGraph V E}
    (hplane : G.IsPlane) {side : V → Bool} (hside : G.ProperSide side)
    (hpar : ∀ e f, e ≠ f → ¬ Joins G f (G.src e) (G.dst e)) :
    ∃ v, degree G v < 4 := by
  by_cases h : ∃ v, degree G v < 2
  · obtain ⟨v, hv⟩ := h
    exact ⟨v, by omega⟩
  · exact exists_degree_lt_four hplane hside hpar
      (fun v => not_lt.mp (fun hv => h ⟨v, hv⟩))

end SymPlGH.Paper.Example
