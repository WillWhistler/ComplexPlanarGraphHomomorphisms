module

public import SymPlGH.Problem.Counting.CountingTM2CanonicalTableauAssignments
public import SymPlGH.Problem.Counting.CountingVerifierCircuitParsimony

/-!
# Public counting problem under canonical tableau wires

For each fixed verifier and fixed canonical bit palette, the public
count equals the number of accepting canonical flat tableau inputs.
This is a direct cardinality transfer through the checked bit-order
bijection.
-/

@[expose] public section

namespace SymPlGH.Statement

open scoped Classical
open SymPlGH.Problem.TM2CanonicalBitIndex
open SymPlGH.Problem.TM2TransitionRelationCircuit

/-- Accepting complete tableau assignments in the explicit canonical
row order. -/
noncomputable def CountingProblem.CanonicalAcceptingInputs
    (problem : CountingProblem)
    (palette : SymPlGH.Problem.TM2CanonicalBitIndex.Palette
      problem.verifierMachine.tm)
    (source : List Bool) : Type :=
  let witnessLength := problem.witnessLength.eval source.length
  let time := problem.verifierTimePolynomial.eval source.length
  let width := problem.verifierStackPolynomial.eval source.length
  {assignment : Fin (witnessLength +
    (time + 1) * palette.dimension width) → Bool //
    (problem.verifierWholeTableauCircuit source).2.eval
      ((palette.flatEquiv witnessLength time width).symm
        assignment) = true}

/-- `problem.CanonicalAcceptingInputs palette source` is finite. -/
noncomputable instance CountingProblem.CanonicalAcceptingInputs.fintype
    (problem : CountingProblem)
    (palette : SymPlGH.Problem.TM2CanonicalBitIndex.Palette
      problem.verifierMachine.tm)
    (source : List Bool) :
    Fintype (problem.CanonicalAcceptingInputs palette source) := by
  classical
  unfold CountingProblem.CanonicalAcceptingInputs
  infer_instance

/-- Accepting inputs of the whole circuit and canonical accepting inputs
are in exact bijection. -/
noncomputable def CountingProblem.acceptingWholeCircuitEquivCanonical
    (problem : CountingProblem)
    (palette : SymPlGH.Problem.TM2CanonicalBitIndex.Palette
      problem.verifierMachine.tm)
    (source : List Bool) :
    (problem.verifierWholeTableauCircuit source).2.AcceptingInputs ≃
      problem.CanonicalAcceptingInputs palette source := by
  let witnessLength := problem.witnessLength.eval source.length
  let time := problem.verifierTimePolynomial.eval source.length
  let width := problem.verifierStackPolynomial.eval source.length
  exact (palette.flatEquiv witnessLength time width).subtypeEquiv
    (by
      intro assignment
      change (problem.verifierWholeTableauCircuit source).2.eval
        assignment = true ↔
        (problem.verifierWholeTableauCircuit source).2.eval
          ((palette.flatEquiv witnessLength time width).symm
            ((palette.flatEquiv witnessLength time width)
              assignment)) = true
      simp)

/-- The source #P count is unchanged by canonical tableau reordering. -/
theorem CountingProblem.count_eq_canonicalTableau
    (problem : CountingProblem)
    (palette : SymPlGH.Problem.TM2CanonicalBitIndex.Palette
      problem.verifierMachine.tm)
    (source : List Bool) :
    problem.count source =
      Fintype.card
        (problem.CanonicalAcceptingInputs palette source) := by
  rw [problem.count_eq_verifierCircuitAcceptingInputs source]
  exact Fintype.card_congr
    (problem.acceptingWholeCircuitEquivCanonical palette source)

end SymPlGH.Statement
