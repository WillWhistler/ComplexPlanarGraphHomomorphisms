module

public import SymPlGH.Problem.Twin.TwinSplitIncidenceValue

/-!
# Class coherence from physical vertex paths

An incidence ordering places the two ends of every edge into nonempty
rows, one row at each original vertex. Consecutive ends in a row are
joined by `1_tw`. Their product is exactly the class-coherence factor
in the twin-splitting incidence value. This is a finite algebraic
statement about the rows; a plane drawing and a costed row compiler
are separate constructions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open Classical

/-- A nonempty ordered row of incident edge ends at each vertex. The
equivalence retains both ends of a loop as distinct occurrences. -/
structure IncidencePathOrdering {V E : Type}
    (G : MultiGraph V E) where
  tailLength : V → ℕ
  darts : (Σ v, Fin (tailLength v + 1)) ≃ E × Bool
  darts_vertex : ∀ q, endVertex G (darts q) = q.1

end SymPlGH.GHStatement
