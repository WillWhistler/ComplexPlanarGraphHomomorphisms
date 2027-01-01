module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixCandidateProductsCodeProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixParallelEdgeQueryProgram
public import SymPlGH.Complexity.Structured.FramedUnaryIndices
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget
public import SymPlGH.Statement.PositiveMomentCountRecoveryProgram

/-!
# Costed graph-product moment rows

The physical candidate-product row pays for one parallel-edge graph
query at each positive exponent. The recovery program applies the
fixed-presentation positive-moment inversion to those answers.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Print parallel-edge queries at exponents `1,...,r`, where `r`
is the source-paid number of distinct nonzero candidate products. -/
noncomputable def graphProductFiberMomentQueryProgram
    {d : ℕ} (P : Presentation d)
    (M : Matrix (Fin d) (Fin d) P.K) :
    Program Code (List Code) bitEncoding
      (listBitEncoding bitEncoding) := by
  let candidates := graphCandidateProductsProgram P M
  let indices := (framedUnaryIndices P.bitEncoding).comp candidates
  let copies := (mapFramedList successorUnary).comp indices
  exact (retainedWordRow parallelEdgeQueryProgram).comp
    ((Program.identity bitEncoding).fanout copies)

/-- The fibre moment query program writes the moment queries. -/
@[simp] theorem graphProductFiberMomentQueryProgram_run
    {d : ℕ} (P : Presentation d)
    (M : Matrix (Fin d) (Fin d) P.K)
    (source : Code) :
    (graphProductFiberMomentQueryProgram P M).run source =
      (List.range ((graphCandidateProductsProgram P M).run source).length).map
        (fun index => fullSupportParallelEdgeCode source (index + 1)) := by
  simp [graphProductFiberMomentQueryProgram, List.map_map,
    Function.comp_def]

/-- Exact-field positive moments are inverted against the same
candidate row that determines the query exponents. -/
noncomputable def graphProductFiberMomentRecoveryProgram
    {d : ℕ} (P : Presentation d)
    (M : Matrix (Fin d) (Fin d) P.K) :
    Program (Code × List P.K) (List P.K)
      (prodBitEncoding bitEncoding
        (listBitEncoding P.bitEncoding))
      (listBitEncoding P.bitEncoding) := by
  let A := bitEncoding
  let V := listBitEncoding P.bitEncoding
  let source := projectFirst A V
  let nodes := (graphCandidateProductsProgram P M).comp source
  let answers := projectSecond A V
  exact P.positiveMomentCountRecoveryProgram.comp
    (nodes.fanout answers)

/-- The fibre moment recovery program recovers the value from the moments. -/
@[simp] theorem graphProductFiberMomentRecoveryProgram_run
    {d : ℕ} (P : Presentation d)
    (M : Matrix (Fin d) (Fin d) P.K)
    (source : Code) (answers : List P.K) :
    (graphProductFiberMomentRecoveryProgram P M).run
        (source, answers) =
      P.positiveMomentCountRecoveryProgram.run
        ((graphCandidateProductsProgram P M).run source, answers) := by
  simp [graphProductFiberMomentRecoveryProgram]

end SymPlGH.Problem.GraphMatrix
