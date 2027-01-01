module

public import SymPlGH.Problem.Matching.MatchingNumericEdgeMaskProgram
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Masked skew adjacency matrix as a standard TM2 program

The program zeroes selected labelled-edge records and then invokes the
nested-row skew matrix producer. It keeps the complete vertex
and edge lists, so neither parallel edges nor isolated vertices require
special handling.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_matchingNumericMaskedSkewMatrixProgram := natBitEncoding
abbrev MatchingNumericMaskedSkewMatrixProgram.NN := prodBitEncoding N_matchingNumericMaskedSkewMatrixProgram N_matchingNumericMaskedSkewMatrixProgram
open MatchingNumericMaskedSkewMatrixProgram
abbrev MatchingNumericMaskedSkewMatrixProgram.B := boolBitEncoding
noncomputable abbrev MatchingNumericMaskedSkewMatrixProgram.edgeEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding NN P.bitEncoding
noncomputable abbrev MatchingNumericMaskedSkewMatrixProgram.verticesEncoding :=
  listBitEncoding N_matchingNumericMaskedSkewMatrixProgram
noncomputable abbrev edgesEncoding
    {d : ℕ} (P : Presentation d) :=
  listBitEncoding (edgeEncoding P)
noncomputable abbrev MatchingNumericMaskedSkewMatrixProgram.inputEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding
    (prodBitEncoding verticesEncoding (edgesEncoding P))
    (listBitEncoding B)

/-- The semantic masked matrix table, with every bit interpreted at the
physical labelled-edge position. -/
def numericMaskedSkewRows
    {K : Type} [AddCommGroup K]
    (vertices : List ℕ)
    (edges : List (NumericWeightedEdge K))
    (keep : List Bool) : List (List K) :=
  numericSkewRows vertices
    (numericMaskWeightedEdges edges keep)

/-- The polynomial-time program sending `((vertices, edges), keep)` to `numericMaskedSkewRows
    vertices edges keep`. -/
noncomputable def numericMaskedSkewRowsProgram
    {d : ℕ} (P : Presentation d) :
    Program
      ((List ℕ × List (NumericWeightedEdge P.K)) × List Bool)
      (List (List P.K))
      (inputEncoding P)
      (presentationNumericMatrixEncoding P) := by
  let original : Program _ _ (inputEncoding P)
      (prodBitEncoding verticesEncoding
        (edgesEncoding P)) :=
    projectFirst
      (prodBitEncoding verticesEncoding
        (edgesEncoding P)) (listBitEncoding B)
  let keep : Program _ _ (inputEncoding P)
      (listBitEncoding B) :=
    projectSecond
      (prodBitEncoding verticesEncoding
        (edgesEncoding P)) (listBitEncoding B)
  let vertices : Program _ _ (inputEncoding P)
      verticesEncoding :=
    (projectFirst verticesEncoding
      (edgesEncoding P)).comp original
  let edges : Program _ _ (inputEncoding P)
      (edgesEncoding P) :=
    (projectSecond verticesEncoding
      (edgesEncoding P)).comp original
  let masked : Program _ _ (inputEncoding P)
      (edgesEncoding P) :=
    (numericMaskWeightedEdgesProgram P).comp
      (edges.fanout keep)
  exact (numericSkewRowsProgram P).comp
    (vertices.fanout masked)

/-- Running `numericMaskedSkewRowsProgram` on `((vertices, edges), keep)` returns
    `numericMaskedSkewRows vertices edges keep`. -/
@[simp] theorem numericMaskedSkewRowsProgram_run
    {d : ℕ} (P : Presentation d)
    (vertices : List ℕ)
    (edges : List (NumericWeightedEdge P.K))
    (keep : List Bool) :
    (numericMaskedSkewRowsProgram P).run
      ((vertices, edges), keep) =
    numericMaskedSkewRows vertices edges keep := by
  simp [numericMaskedSkewRowsProgram,
    numericMaskedSkewRows]

end SymPlGH.Problem.Matching
