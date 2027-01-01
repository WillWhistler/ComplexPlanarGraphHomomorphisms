module

public import SymPlGH.Statement.FiniteGraphCode
public import SymPlGH.Problem.Degree.DegreeWeighted

/-!
# Degree under finite graph numbering

Renaming vertices and edge occurrences preserves the incidence degree,
including the two ends of a loop. This applies to the public numeric code
of a finite graph.
-/

@[expose] public section

namespace PlanarCounting.Statement

open Classical

variable {V V' E E' : Type}
  [Fintype E] [Fintype E']

/-- Relabelling keeps the degrees. -/
theorem MultiGraph.degree_relabel (G : MultiGraph V E)
    (vertices : V ≃ V') (edges : E ≃ E') (v : V') :
    (G.relabel vertices edges).degree v = G.degree (vertices.symm v) := by
  classical
  unfold MultiGraph.degree
  congr 1
  · rw [Finset.card_filter, Finset.card_filter]
    symm
    apply Fintype.sum_equiv edges
    intro e
    simp [MultiGraph.relabel,
      Equiv.apply_eq_iff_eq_symm_apply]
  · rw [Finset.card_filter, Finset.card_filter]
    symm
    apply Fintype.sum_equiv edges
    intro e
    simp [MultiGraph.relabel,
      Equiv.apply_eq_iff_eq_symm_apply]

variable [Fintype V]

end PlanarCounting.Statement
