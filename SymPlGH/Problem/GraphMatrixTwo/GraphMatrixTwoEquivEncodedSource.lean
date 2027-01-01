module

public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivPrintedAlignment
public import SymPlGH.Encoding.Subtype

/-!
# Encoded canonical weighted-CSP source

Two checked binary graph words carry the first- and second-coordinate
equality constraints. Their common declared vertex count is the
number of weighted-CSP variable occurrences. The subtype proof is
erased from the public bit encoding, so its cost is the pair of source
words. The exact weighted value uses the equivalence closures of the
two physical edge lists.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

/-- Two equality graph words on the same variable-occurrence set. -/
abbrev TwoEquivCode :=
  { pair : Code × Code //
    pair.1.val.variableCount = pair.2.val.variableCount }

/-- Public paired encoding, with only the equality proof erased. -/
noncomputable def twoEquivCodeBitEncoding :
    BitEncoding TwoEquivCode :=
  BitEncoding.restrict
    (prodBitEncoding bitEncoding bitEncoding)
    (fun pair : Code × Code =>
      pair.1.val.variableCount = pair.2.val.variableCount)

/-- A typed pair of edge lists gives a canonical encoded source. -/
def twoEquivCodeOfEdges
    {n : ℕ} (first second : List (Fin n × Fin n)) :
    TwoEquivCode :=
  ⟨(ofEdges n first, ofEdges n second), rfl⟩

/-- Regard the second equality edge list on the first word's
declared variable set, using the source's count-equality witness. -/
def twoEquivSecondEdges (input : TwoEquivCode) :
    List (Fin input.val.1.val.variableCount ×
      Fin input.val.1.val.variableCount) :=
  (edgesOfCode input.val.2).map fun edge =>
    (Fin.cast input.property.symm edge.1,
      Fin.cast input.property.symm edge.2)

/-- The second edges of the code built from `first` and `second` are `second`. -/
@[simp] theorem twoEquivSecondEdges_ofEdges
    {n : ℕ} (first second : List (Fin n × Fin n)) :
    twoEquivSecondEdges (twoEquivCodeOfEdges first second) =
      second := by
  change (edgesOfCode (ofEdges n second)).map
      (fun edge =>
        (Fin.cast rfl edge.1, Fin.cast rfl edge.2)) =
      second
  simp [edgesOfCode_ofEdges]
  rfl

end SymPlGH.Problem.GraphMatrix
