module

public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivTagAlignment

/-!
# Alignment of the costed two-equivalence graph printer

For canonical root and label rows, every tagged raw edge has both
endpoints in the printed origin list. The total compact-origin writer
therefore keeps every source occurrence and emits the same checked
code as the finite root-indexed class graph.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Problem.CSP
open scoped Classical BigOperators

private theorem flatten_map_singleton
    {α β : Type*} (entries : List α) (f : α → β) :
    (entries.map fun entry => [f entry]).flatten =
      entries.map f := by
  induction entries with
  | nil => rfl
  | cons head tail ih => simp [ih]

/-- Edge extraction is a right inverse to the public graph writer,
including loops and repeated occurrences. -/
theorem edgesOfCode_ofEdges
    {n : ℕ} (edges : List (Fin n × Fin n)) :
    edgesOfCode (ofEdges n edges) = edges := by
  apply List.ext_getElem
  · rw [edgesOfCode_length]
    simp [ofEdges]
  · intro i hi hj
    simp [edgesOfCode, ofEdges, RawInstance.variableAt,
      RawInstance.constraintAt, SymPlGH.Encoding.Table.entry,
      SymPlGH.Encoding.Table.boundedEntry]
    rfl

end SymPlGH.Problem.GraphMatrix
