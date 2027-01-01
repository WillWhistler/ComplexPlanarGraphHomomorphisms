module

public import SymPlGH.Problem.Counting.CountingVerifierCanonicalStepBitStreams
public import SymPlGH.Problem.Counting.CountingVerifierCanonicalExplicitRowInputs
public import SymPlGH.Problem.Counting.CountingTableauPostfixWireMaps
public import SymPlGH.Complexity.Structured.UnaryConversion

/-!
# Physical second-row input streams for a local transition

The second row starts immediately after the first canonical row.
The verifier's source-paid unary bit dimension is converted to binary
and used to shift every explicit canonical row-input token. The
result is the exact typed second-row input literal for each bit.
-/

@[expose] public section

namespace SymPlGH.Problem.VerifierCanonicalNextRowShift

open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.TM2CanonicalBitIndex
open SymPlGH.Problem.VerifierCanonicalInitialBitStreams
open SymPlGH.Problem.VerifierCanonicalExplicitRowInputs
open SymPlGH.Problem.TableauPostfixWireMaps

abbrev N_countingVerifierCanonicalNextRowShift := natBitEncoding
abbrev T_countingVerifierCanonicalNextRowShift := prodBitEncoding N_countingVerifierCanonicalNextRowShift N_countingVerifierCanonicalNextRowShift
abbrev L_countingVerifierCanonicalNextRowShift := listBitEncoding T_countingVerifierCanonicalNextRowShift
abbrev R_countingVerifierCanonicalNextRowShift := listBitEncoding L_countingVerifierCanonicalNextRowShift
abbrev B_countingVerifierCanonicalNextRowShift := bitstringEncoding

/-- Exact binary row dimension, computed from the public source word
through its unary-payable polynomial. -/
noncomputable def rowDimensionBinary
    (problem : CountingProblem) :
    Program (List Bool) ℕ B_countingVerifierCanonicalNextRowShift N_countingVerifierCanonicalNextRowShift :=
  unaryToBinary.comp
    (VerifierDimensionsProgram.rowBits problem)

/-- The row dimension program computes the row dimension. -/
@[simp] theorem rowDimensionBinary_run
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (rowDimensionBinary problem).run source =
      palette.dimension
        (problem.verifierStackPolynomial.eval source.length) := by
  rw [rowDimensionBinary, Program.comp_run,
    unaryToBinary_run,
    VerifierDimensionsProgram.rowBits_run]
  exact (palette.dimension_eq_card _).symm

/-- Physical shift of every explicit row-input stream into the
second half of a local pair of rows. -/
noncomputable def program
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Program (List Bool) (List (List (ℕ × ℕ))) B_countingVerifierCanonicalNextRowShift R_countingVerifierCanonicalNextRowShift :=
  (retainedWordRow shiftStream).comp
    ((rowDimensionBinary problem).fanout
      (VerifierCanonicalExplicitRowInputs.program
        problem palette))

/-- The program writes the second-row input streams of a local transition. -/
@[simp] theorem program_run
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (program problem palette).run source =
      ((VerifierCanonicalExplicitRowInputs.program
        problem palette).run source).map
          (fun stream =>
            stream.map
              (SymPlGH.Problem.BooleanExpression.PostfixReindex.mapInputToken
                (fun wire =>
                  palette.dimension
                    (problem.verifierStackPolynomial.eval source.length) +
                    wire))) := by
  simp [program,
    rowDimensionBinary_run problem palette]

/-- Exact second-row input token at every canonical row coordinate. -/
theorem program_bitList
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (program problem palette).run source =
      (bitList problem.verifierMachine.tm palette
        (problem.verifierStackPolynomial.eval source.length)).map
        (fun bit =>
          [(2, palette.dimension
            (problem.verifierStackPolynomial.eval source.length) +
            (palette.wire
              (problem.verifierStackPolynomial.eval source.length)
              bit).val)]) := by
  rw [program_run,
    VerifierCanonicalExplicitRowInputs.program_bitList]
  simp [List.map_map,
    SymPlGH.Problem.BooleanExpression.PostfixReindex.mapInputToken]

end SymPlGH.Problem.VerifierCanonicalNextRowShift
