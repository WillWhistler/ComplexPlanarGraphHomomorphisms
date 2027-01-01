module

public import SymPlGH.Problem.PaperBOGraphCode
public import SymPlGH.Problem.GraphMatrix.GraphMatrixCableRawProgram
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOTypedRuntimePacketConcrete
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import SymPlGH.Problem.Planar.PlanarHomFPFinal

/-!
# Public planar GH algorithm from matrix-language paper BO

The GH field is presented to the checked-CSP evaluator with the same
rational coordinates. The public graph writer, local graph evaluator,
and fixed-field answer writer then compose into the challenge's exact
standard-TM2 polynomial-time algorithm predicate.
-/

@[expose] public section

namespace PlanarCounting.Statement

open PlanarCounting.Statement
open SymPlGH.Problem
open SymPlGH.Problem.GraphMatrix
open SymPlGH.Complexity

/-- The GH coefficient field as a value-code presentation on the
matrix's colour domain. The empty palette is not read by the
matrix-language CSP evaluator. -/
def ExactFieldPresentation.toMatrixValuePresentation
    (F : ExactFieldPresentation) (q : ℕ) :
    SymPlGH.Statement.Presentation q where
  K := F.K
  field := F.field
  algebra := F.algebra
  dimension := F.dimension
  coordinates := F.coordinates
  intoQbar := F.intoQbar
  palette := ⟨[], []⟩

end PlanarCounting.Statement

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.Problem
open SymPlGH.Problem.GraphMatrix
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

end SymPlGH.GHStatement
