module

public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveCandidateNodes
public import SymPlGH.Problem.GraphMatrix.GraphMatrixDirectedBipartiteEndpointProgram
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion

/-!
# Candidate products from a checked graph code

The graph's physical endpoint row supplies its edge count in unary.
The fixed-table candidate-product program therefore prints a
polynomial row directly from the public graph source.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_graphMatrixCandidateProductsCodeProgram := natBitEncoding
abbrev U_graphMatrixCandidateProductsCodeProgram := unaryNatBitEncoding

/-- Read the checked graph's edge-occurrence count in unary. -/
noncomputable def graphEdgeCountUnaryProgram :
    Program Code ℕ bitEncoding U_graphMatrixCandidateProductsCodeProgram :=
  (framedListLengthUnary N_graphMatrixCandidateProductsCodeProgram).comp (endpointRowProgram 0)

/-- `graphEdgeCountUnaryProgram` returns the number of edges of the source graph. -/
@[simp] theorem graphEdgeCountUnaryProgram_run (source : Code) :
    graphEdgeCountUnaryProgram.run source =
      (edgesOfCode source).length := by
  simp [graphEdgeCountUnaryProgram, edgesOfCode_length]

/-- Print distinct nonzero products of the fixed exact table using
the physical graph edge count as exponent cap. -/
noncomputable def graphCandidateProductsProgram
    {d : ℕ} (P : Presentation d)
    (M : Matrix (Fin d) (Fin d) P.K) :
    Program Code (List P.K) bitEncoding
      (listBitEncoding P.bitEncoding) :=
  (P.distinctNonzeroCandidateProductsProgram
    (matrixEntryRow M)).comp graphEdgeCountUnaryProgram

/-- The candidate products program lists the candidate products of a checked graph code. -/
@[simp] theorem graphCandidateProductsProgram_run
    {d : ℕ} (P : Presentation d)
    (M : Matrix (Fin d) (Fin d) P.K)
    (source : Code) :
    (graphCandidateProductsProgram P M).run source =
      (P.distinctNonzeroCandidateProductsProgram
        (matrixEntryRow M)).run (edgesOfCode source).length := by
  simp [graphCandidateProductsProgram]

/-- The candidate products are listed without repetition. -/
theorem graphCandidateProductsProgram_nodup
    {d : ℕ} (P : Presentation d)
    (M : Matrix (Fin d) (Fin d) P.K)
    (source : Code) :
    ((graphCandidateProductsProgram P M).run source).Nodup := by
  rw [graphCandidateProductsProgram_run]
  exact P.distinctNonzeroCandidateProducts_nodup
    (matrixEntryRow M) (edgesOfCode source).length

end SymPlGH.Problem.GraphMatrix
