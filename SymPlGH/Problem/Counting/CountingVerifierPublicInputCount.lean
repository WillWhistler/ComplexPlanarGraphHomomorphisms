module

public import SymPlGH.Problem.Counting.CountingVerifierDimensionsProgram
public import SymPlGH.Problem.Counting.CountingUnaryCountTranscoder

/-!
# Public-unary tableau circuit input count

The verifier's whole-tableau input dimension is already computed from
the literal source word in structured unary. The checked finite
transcoder changes only its encoding to the public unary word used by
the official circuit serializer.
-/

@[expose] public section

namespace SymPlGH.Problem.VerifierDimensionsProgram

open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The public-unary external input width for the verifier circuit. -/
noncomputable def publicWholeInputCount
    (problem : CountingProblem) :
    Program (List Bool) ℕ bitstringEncoding
      ThreeCNF.bitizedUnaryCountEncoding :=
  PublicUnaryCount.FramedToPublic.toPublic.comp
    (wholeInputCount problem)

/-- The public input count program computes the whole input count. -/
@[simp] theorem publicWholeInputCount_run
    (problem : CountingProblem) (source : List Bool) :
    (publicWholeInputCount problem).run source =
      problem.verifierWholeInputPolynomial.eval source.length := by
  simp [publicWholeInputCount]

end SymPlGH.Problem.VerifierDimensionsProgram
