module

public import SymPlGH.Problem.Matching.MatchingNumericSkewRowProgram
public import SymPlGH.Problem.PresentationPfaffianSchurEntryMachine

/-!
# Polynomial-time skew adjacency matrix table

The input has a physical vertex-identifier list and a physical labelled
edge list. Two nested retained-word row hosts print the complete matrix;
the fixed-field summation program handles parallel edges in each cell.
The output is the doubly framed nested-list encoding used by the exact
Pfaffian evaluator.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

abbrev N_matchingNumericSkewMatrixProgram := natBitEncoding
abbrev MatchingNumericSkewMatrixProgram.NN := prodBitEncoding N_matchingNumericSkewMatrixProgram N_matchingNumericSkewMatrixProgram
open MatchingNumericSkewMatrixProgram
noncomputable abbrev MatchingNumericSkewMatrixProgram.edgeEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding NN P.bitEncoding
noncomputable abbrev vertexListEncoding :=
  listBitEncoding N_matchingNumericSkewMatrixProgram
noncomputable abbrev MatchingNumericSkewMatrixProgram.edgeListEncoding
    {d : ℕ} (P : Presentation d) :=
  listBitEncoding (edgeEncoding P)
noncomputable abbrev matrixInputEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding vertexListEncoding (edgeListEncoding P)

/-- The rows of the skew adjacency matrix. -/
def numericSkewRows
    {K : Type} [AddCommGroup K]
    (vertices : List ℕ)
    (edges : List (NumericWeightedEdge K)) :
    List (List K) :=
  vertices.map fun row => numericSkewRow row edges vertices

/-- One retained vertex identifier and the complete edge table produce
the corresponding skew adjacency row. -/
noncomputable def numericSkewMatrixRowProgram
    {d : ℕ} (P : Presentation d) :
    Program
      ((List ℕ × List (NumericWeightedEdge P.K)) × ℕ)
      (List P.K)
      (prodBitEncoding (matrixInputEncoding P) N_matchingNumericSkewMatrixProgram)
      (listBitEncoding P.bitEncoding) := by
  let context : Program _ _
      (prodBitEncoding (matrixInputEncoding P) N_matchingNumericSkewMatrixProgram)
      (matrixInputEncoding P) :=
    projectFirst (matrixInputEncoding P) N_matchingNumericSkewMatrixProgram
  let row : Program _ _
      (prodBitEncoding (matrixInputEncoding P) N_matchingNumericSkewMatrixProgram) N_matchingNumericSkewMatrixProgram :=
    projectSecond (matrixInputEncoding P) N_matchingNumericSkewMatrixProgram
  let vertices : Program _ _
      (prodBitEncoding (matrixInputEncoding P) N_matchingNumericSkewMatrixProgram)
      vertexListEncoding :=
    (projectFirst vertexListEncoding
      (edgeListEncoding P)).comp context
  let edges : Program _ _
      (prodBitEncoding (matrixInputEncoding P) N_matchingNumericSkewMatrixProgram)
      (edgeListEncoding P) :=
    (projectSecond vertexListEncoding
      (edgeListEncoding P)).comp context
  exact (numericSkewRowProgram P).comp
    ((row.fanout edges).fanout vertices)

/-- Running `numericSkewMatrixRowProgram` on `((vertices, edges), row)` returns `numericSkewRow row
    edges vertices`. -/
@[simp] theorem numericSkewMatrixRowProgram_run
    {d : ℕ} (P : Presentation d)
    (vertices : List ℕ)
    (edges : List (NumericWeightedEdge P.K))
    (row : ℕ) :
    (numericSkewMatrixRowProgram P).run
        ((vertices, edges), row) =
      numericSkewRow row edges vertices := by
  simp [numericSkewMatrixRowProgram]

/-- Standard TM2 construction of a complete square skew adjacency
table from physically framed vertices and labelled edges. -/
noncomputable def numericSkewRowsProgram
    {d : ℕ} (P : Presentation d) :
    Program
      (List ℕ × List (NumericWeightedEdge P.K))
      (List (List P.K))
      (matrixInputEncoding P)
      (presentationNumericMatrixEncoding P) := by
  let input := Program.identity (matrixInputEncoding P)
  let vertices := projectFirst vertexListEncoding
    (edgeListEncoding P)
  exact (retainedWordRow
    (numericSkewMatrixRowProgram P)).comp
      (input.fanout vertices)

/-- Running `numericSkewRowsProgram` on `(vertices, edges)` returns `numericSkewRows vertices
    edges`. -/
@[simp] theorem numericSkewRowsProgram_run
    {d : ℕ} (P : Presentation d)
    (vertices : List ℕ)
    (edges : List (NumericWeightedEdge P.K)) :
    (numericSkewRowsProgram P).run
        (vertices, edges) =
      numericSkewRows vertices edges := by
  simp [numericSkewRowsProgram, numericSkewRows]

end SymPlGH.Problem.Matching
