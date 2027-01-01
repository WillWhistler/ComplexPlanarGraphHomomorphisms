module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixDirectedBipartiteCount
public import SymPlGH.Problem.GraphMatrix.GraphMatrixNormalize
public import SymPlGH.Reduction.Basic

/-!
# Semantic directed-double graph reduction

Bulatov–Grohe's directed upper-right double can be evaluated with
at most one query to the original square matrix on the same graph
code. An input using a vertex as both source and target has value
zero; otherwise the known factor is two to the declared isolate count.
The costed public word scanner and exact-field multiplication machine
are separate from this finite-query value theorem.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Reduction.Exact

/-- A declared vertex occurs in both endpoint columns. -/
def HasDirectedConflict (code : Code) : Prop :=
  ∃ v : Fin code.val.variableCount,
    SourceVertex (edgesOfCode code) v ∧
      TargetVertex (edgesOfCode code) v

/-- Whether `HasDirectedConflict code` holds is decidable. -/
instance hasDirectedConflictDecidable (code : Code) :
    Decidable (HasDirectedConflict code) := by
  unfold HasDirectedConflict
  infer_instance

end SymPlGH.Problem.GraphMatrix
