module

public import SymPlGH.Problem.Counting.CountingVerifierCanonicalExplicitRowInputs
public import SymPlGH.Problem.Counting.CountingTableauPostfixWireMaps
public import SymPlGH.Complexity.Structured.UnaryConversion

/-!
# Shift canonical row-input tokens past the witness prefix

The initial relation's external wires consist of witness bits followed
by one canonical row. The witness length is computed in unary from the
public source, converted to binary, then retained while every framed
row-input stream is shifted by that numeric offset.
-/

@[expose] public section

namespace SymPlGH.Problem.VerifierCanonicalInitialRowShift

open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.TM2CanonicalBitIndex
open SymPlGH.Problem.VerifierCanonicalInitialBitStreams
open SymPlGH.Problem.VerifierCanonicalExplicitRowInputs
open SymPlGH.Problem.TableauPostfixWireMaps

abbrev N_countingVerifierCanonicalInitialRowShift := natBitEncoding
abbrev T_countingVerifierCanonicalInitialRowShift := prodBitEncoding N_countingVerifierCanonicalInitialRowShift N_countingVerifierCanonicalInitialRowShift
abbrev L_countingVerifierCanonicalInitialRowShift := listBitEncoding T_countingVerifierCanonicalInitialRowShift
abbrev R_countingVerifierCanonicalInitialRowShift := listBitEncoding L_countingVerifierCanonicalInitialRowShift
abbrev B_countingVerifierCanonicalInitialRowShift := bitstringEncoding

/-- Physical binary witness width computed from the public source. -/
noncomputable def witnessLengthBinary
    (problem : CountingProblem) :
    Program (List Bool) ℕ B_countingVerifierCanonicalInitialRowShift N_countingVerifierCanonicalInitialRowShift :=
  unaryToBinary.comp
    (VerifierDimensionsProgram.sourcePolynomial
      problem.witnessLength)

/-- The witness length program computes the witness length. -/
@[simp] theorem witnessLengthBinary_run
    (problem : CountingProblem)
    (source : List Bool) :
    (witnessLengthBinary problem).run source =
      problem.witnessLength.eval source.length := by
  simp [witnessLengthBinary]

/-- Physical shift of every canonical row input stream by the
source-paid binary witness width. -/
noncomputable def program
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Program (List Bool) (List (List (ℕ × ℕ))) B_countingVerifierCanonicalInitialRowShift R_countingVerifierCanonicalInitialRowShift :=
  (retainedWordRow shiftStream).comp
    ((witnessLengthBinary problem).fanout
      (VerifierCanonicalExplicitRowInputs.program
        problem palette))

/-- The program shifts the row-input tokens past the witness prefix. -/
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
                  problem.witnessLength.eval source.length + wire))) := by
  simp [program]

/-- Exact typed external input token for every initial-row bit,
including the witness prefix. -/
theorem program_bitList
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (program problem palette).run source =
      (bitList problem.verifierMachine.tm palette
        (problem.verifierStackPolynomial.eval source.length)).map
        (fun bit =>
          [(2, problem.witnessLength.eval source.length +
            (palette.wire
              (problem.verifierStackPolynomial.eval source.length)
              bit).val)]) := by
  rw [program_run,
    VerifierCanonicalExplicitRowInputs.program_bitList]
  simp [List.map_map,
    SymPlGH.Problem.BooleanExpression.PostfixReindex.mapInputToken]

end SymPlGH.Problem.VerifierCanonicalInitialRowShift
