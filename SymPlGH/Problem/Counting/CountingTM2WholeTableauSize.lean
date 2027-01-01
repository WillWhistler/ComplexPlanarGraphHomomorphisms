module

public import SymPlGH.Problem.Counting.CountingTM2WholeTableauFormula

/-!
# Gate bound for the complete fixed-time tableau circuit

The local initial, transition and final row relations each have size
linear in the public row bit count. Reindexing preserves size; the
finite conjunction over `time` transitions therefore has a gate bound
linear in `time * rowBits`. For a public verifier both factors already
have source-length polynomial bounds.
-/

@[expose] public section

namespace SymPlGH.Problem.TM2WholeTableauSize

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Problem.BooleanExpression
open SymPlGH.Problem.TM2FiniteBitCoding
open SymPlGH.Problem.TM2TransitionRelationCircuit
open SymPlGH.Problem.TM2InitialRelationCircuit
open SymPlGH.Problem.TM2TargetRowCircuit
open SymPlGH.Problem.TM2WholeTableauFormula

/-- The circuit of the complete fixed-time tableau. -/
noncomputable def circuit
    (tm : Turing.FinTM2)
    (alphabet : Alphabet → tm.Γ tm.k₀)
    (source : List Bool) (witnessLength time width : ℕ)
    (target : tm.Cfg) :=
  (formula tm alphabet source witnessLength time width
    target).closedCircuit

end SymPlGH.Problem.TM2WholeTableauSize
