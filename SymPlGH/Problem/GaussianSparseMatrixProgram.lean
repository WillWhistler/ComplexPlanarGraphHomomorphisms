module

public import SymPlGH.Algorithm.Pfaffian.GaussianSparseMatrix
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Standard TM2 compiler for the wire and total Gaussian matrices

Input is a physical mode-identifier list and two physically framed
signed quadratic edge lists. The machine prints the wire matrix `E`
and the total matrix `A + E` using the certified skew-adjacency
producer. It does not infer a Gaussian chart from a tensor table.
-/

@[expose] public section

namespace SymPlGH.Problem.Gaussian

open SymPlGH.Statement
open SymPlGH.Problem.Matching
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_gaussianSparseMatrixProgram := natBitEncoding
abbrev NN_gaussianSparseMatrixProgram := prodBitEncoding N_gaussianSparseMatrixProgram N_gaussianSparseMatrixProgram
noncomputable abbrev edgeEncoding_gaussianSparseMatrixProgram
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding NN_gaussianSparseMatrixProgram P.bitEncoding
noncomputable abbrev edgeListEncoding_gaussianSparseMatrixProgram
    {d : ℕ} (P : Presentation d) :=
  listBitEncoding (edgeEncoding_gaussianSparseMatrixProgram P)
abbrev GaussianSparseMatrixProgram.verticesEncoding := listBitEncoding N_gaussianSparseMatrixProgram
open GaussianSparseMatrixProgram

/-- The physical sparse packet contains a canonical vertex list and
separate local and wire quadratic edge lists. -/
abbrev SparseMatrixData (K : Type) :=
  List ℕ ×
    (List (NumericWeightedEdge K) ×
      List (NumericWeightedEdge K))

/-- The bit encoding of `SparseMatrixData P.K`. -/
noncomputable def sparseMatrixDataEncoding
    {d : ℕ} (P : Presentation d) :
    BitEncoding (SparseMatrixData P.K) :=
  prodBitEncoding verticesEncoding
    (prodBitEncoding (edgeListEncoding_gaussianSparseMatrixProgram P)
      (edgeListEncoding_gaussianSparseMatrixProgram P))

/-- The output order is `(E, A+E)`. -/
noncomputable def sparseGaussianMatricesProgram
    {d : ℕ} (P : Presentation d) :
    Program
      (SparseMatrixData P.K)
      (List (List P.K) × List (List P.K))
      (sparseMatrixDataEncoding P)
      (prodBitEncoding
        (presentationNumericMatrixEncoding P)
        (presentationNumericMatrixEncoding P)) := by
  let pairEncoding :=
    prodBitEncoding (edgeListEncoding_gaussianSparseMatrixProgram P)
      (edgeListEncoding_gaussianSparseMatrixProgram P)
  let vertices := projectFirst verticesEncoding
    pairEncoding
  let pair := projectSecond verticesEncoding
    pairEncoding
  let wire := (projectSecond (edgeListEncoding_gaussianSparseMatrixProgram P)
    (edgeListEncoding_gaussianSparseMatrixProgram P)).comp pair
  let joined := (appendFramedList
    (edgeEncoding_gaussianSparseMatrixProgram P)).comp pair
  let wireMatrix :=
    (numericSkewRowsProgram P).comp
      (vertices.fanout wire)
  let totalMatrix :=
    (numericSkewRowsProgram P).comp
      (vertices.fanout joined)
  exact wireMatrix.fanout totalMatrix

/-- The sparse Gaussian matrices program computes the sparse matrices. -/
@[simp] theorem sparseGaussianMatricesProgram_run
    {d : ℕ} (P : Presentation d)
    (data : SparseMatrixData P.K) :
    (sparseGaussianMatricesProgram P).run data =
      (numericSkewRows data.1 data.2.2,
        numericSkewRows data.1
          (data.2.1 ++ data.2.2)) := by
  simp [sparseGaussianMatricesProgram]
  rw [appendFramedList_run]

end SymPlGH.Problem.Gaussian
