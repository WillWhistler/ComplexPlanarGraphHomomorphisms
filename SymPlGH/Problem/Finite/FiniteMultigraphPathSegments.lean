module

public import SymPlGH.Problem.Finite.FiniteMultigraphSeriesRank
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Control.Applicative
public import Mathlib.Data.Set.Piecewise
/-!
# Selected intervals along a series-stretched edge

Path positions are `0, ..., k+1`. Position zero is the original
source, position `k+1` is the original target, and the others are
internal vertices. Selecting every edge position in an interval
connects its endpoint vertices in the stretched graph. This lemma is
the reachability input for the general indexed-gap quotient.
-/

@[expose] public section

namespace SymPlGH.Problem.EdgeOccurrenceGraph

variable {V E : Type*}

/-- Vertex at a numbered path position, including original endpoints. -/
def pathVertex (graph : EdgeOccurrenceGraph V E)
    (k : ℕ) (edge : E) (position : Fin (k + 2)) :
    SeriesVertex V E k :=
  if hZero : position.val = 0 then
    Sum.inl (graph.source edge)
  else if hLast : position.val = k + 1 then
    Sum.inl (graph.target edge)
  else
    Sum.inr (edge, ⟨position.val - 1, by omega⟩)

/-- The first vertex of the path of an edge is its source. -/
@[simp] theorem pathVertex_zero (graph : EdgeOccurrenceGraph V E)
    (k : ℕ) (edge : E) :
    pathVertex graph k edge 0 = Sum.inl (graph.source edge) := by
  simp [pathVertex]

/-- The last vertex of the path of an edge is its target. -/
@[simp] theorem pathVertex_last (graph : EdgeOccurrenceGraph V E)
    (k : ℕ) (edge : E) :
    pathVertex graph k edge
      (⟨k + 1, by omega⟩ : Fin (k + 2)) =
      Sum.inl (graph.target edge) := by
  simp [pathVertex]

/-- Vertex `index + 1` of the path stretched along `edge` with `k` internal vertices is the
    internal vertex `(edge, index)`. -/
@[simp] theorem pathVertex_internal
    (graph : EdgeOccurrenceGraph V E) (k : ℕ)
    (edge : E) (index : Fin k) :
    pathVertex graph k edge
      (⟨index.val + 1, by omega⟩ : Fin (k + 2)) =
      Sum.inr (edge, index) := by
  have hIndexNotLast : index.val ≠ k := by omega
  simp [pathVertex, hIndexNotLast]

end SymPlGH.Problem.EdgeOccurrenceGraph
