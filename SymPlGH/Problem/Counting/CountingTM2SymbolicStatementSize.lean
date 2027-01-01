module

public import SymPlGH.Problem.Counting.CountingTM2SymbolicSizePrimitives
/-!
# Width-independent bound for an entire TM2 statement

The fixed statement tree is charged recursively. A push, read, or load
applies a finite lookup bound; a branch pays for its test and both
symbolic outputs. This counts the formulas constructed for both
branches even though semantic correctness needs only the executed one.
The resulting number depends on the machine statement, not the public
tableau width or input length.
-/

@[expose] public section

namespace SymPlGH.Problem.TM2SymbolicStatementSize

open scoped Classical
open SymPlGH.Problem.TM2FiniteAlphabet
open SymPlGH.Problem.TM2SymbolicConfiguration
open SymPlGH.Problem.TM2SymbolicControl
open SymPlGH.Problem.TM2SymbolicStatement
open SymPlGH.Problem.TM2SymbolicSizePrimitives

/-- A width-independent maximum formula size after the complete
fixed statement is symbolically interpreted. -/
noncomputable def stmtBound (tm : Turing.FinTM2) :
    Turing.TM2.Stmt tm.Γ tm.Λ tm.σ → ℕ → ℕ
  | .push _ _ rest, limit =>
      stmtBound tm rest (stateBound tm limit)
  | .peek target _ rest, limit =>
      stmtBound tm rest (readBound tm target limit)
  | .pop target _ rest, limit =>
      stmtBound tm rest (readBound tm target limit)
  | .load _ rest, limit =>
      stmtBound tm rest (stateBound tm limit)
  | .branch _ first second, limit =>
      2 * stateBound tm limit +
        stmtBound tm first limit + stmtBound tm second limit + 7
  | .goto _, limit => stateBound tm limit
  | .halt, limit => limit + 1

end SymPlGH.Problem.TM2SymbolicStatementSize
