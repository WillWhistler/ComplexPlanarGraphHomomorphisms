module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixPowerInterpolationPrograms
public import SymPlGH.Reduction.StructuredFiniteQuery
public import SymPlGH.Complexity.SizeRelation
public import Mathlib.Tactic

/-!
# Source-paid natural answer size for exponent-polynomial samples

The fixed exponent table gives a fixed upper bound on every matrix
entry. Each scheduled graph has the original declared vertices and
at most `m * (m * max(E))` edge occurrences. The exact natural
answers therefore have polynomial binary length, and so does the
complete framed response row.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity

/-- The natural answer transcript for the complete physical query
row. -/
noncomputable def exponentGraphAnswerRow
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ)
    (source : Code) : List ℕ :=
  ((exponentGraphQueryRowProgram E).run source).map
    (value fun i j => 2 ^ E i j)

/-- The answer row has one entry more than the number of edges times the maximal exponent. -/
@[simp] theorem exponentGraphAnswerRow_length
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ)
    (source : Code) :
    (exponentGraphAnswerRow E source).length =
      (edgesOfCode source).length * exponentTableMax E + 1 := by
  simp [exponentGraphAnswerRow,
    exponentGraphQueryRowProgram_run]

end SymPlGH.Problem.GraphMatrix
