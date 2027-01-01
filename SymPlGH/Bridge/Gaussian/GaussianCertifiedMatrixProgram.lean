module

public import SymPlGH.Problem.GaussianSparseMatrixProgram
public import SymPlGH.Bridge.Presented.PresentedPfaffianEvaluator

/-!
# Certified even-square skew Gaussian matrices

The physical compiler prints `(E, A+E)` and the erased shape proofs
certify both matrices for the exact fixed-field Pfaffian program.
The canonical mode list is supplied in the input; no exponentially
large list is generated from a binary mode count.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.Gaussian
open SymPlGH.Algorithm.Pfaffian.Gaussian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open scoped Classical

/-- The sparse data has index list `0, …, 2m - 1` and off-diagonal edges. -/
def IsCertifiedSparseMatrixData
    {d : ℕ} (P : Presentation d)
    (data : SparseMatrixData P.K) : Prop :=
  ∃ m : ℕ,
    data.1 = List.range (2 * m) ∧
      EdgeListOffDiagonal data.2.1 ∧
        EdgeListOffDiagonal data.2.2

/-- Certified sparse matrix data. -/
abbrev CertifiedSparseMatrixData
    {d : ℕ} (P : Presentation d) :=
  {data : SparseMatrixData P.K //
    IsCertifiedSparseMatrixData P data}

/-- The bit encoding of `CertifiedSparseMatrixData P`. -/
noncomputable def certifiedSparseMatrixDataEncoding
    {d : ℕ} (P : Presentation d) :
    BitEncoding (CertifiedSparseMatrixData P) :=
  BitEncoding.restrict
    (sparseMatrixDataEncoding P)
    (IsCertifiedSparseMatrixData P)

/-- Mathematical `(E, A+E)` matrices carried by the physical rows.
The local and wire lists are separate and the same half-order is used
for both. -/
noncomputable def certifiedGaussianMatrices
    {d : ℕ} (P : Presentation d)
    (input : CertifiedSparseMatrixData P) :
    PresentedSkewEvenRows P ×
      PresentedSkewEvenRows P := by
  let data := input.val
  let m := Classical.choose input.property
  have hdata := Classical.choose_spec input.property
  let E := sparseQuadraticMatrix m data.2.2
  let A := sparseQuadraticMatrix m data.2.1
  let rows := (sparseGaussianMatricesProgram P).run data
  have hE : rows.1 = presentationMatrixRows E := by
    dsimp only [rows]
    rw [sparseGaussianMatricesProgram_run,
      hdata.1]
    exact numericSkewRows_range_eq_sparseQuadraticMatrix
      m data.2.2
  have htotal : rows.2 =
      presentationMatrixRows (A + E) := by
    dsimp only [rows]
    rw [sparseGaussianMatricesProgram_run,
      hdata.1]
    rw [← sparseQuadraticMatrix_append]
    exact numericSkewRows_range_eq_sparseQuadraticMatrix
      m (data.2.1 ++ data.2.2)
  refine (⟨rows.1, ⟨m, E, hE, ?_⟩⟩,
    ⟨rows.2, ⟨m, A + E, htotal, ?_⟩⟩)
  · exact sparseQuadraticMatrix_skew
      m data.2.2 hdata.2.2
  · rw [← sparseQuadraticMatrix_append]
    exact sparseQuadraticMatrix_skew m
      (data.2.1 ++ data.2.2)
        ((edgeListOffDiagonal_append
          data.2.1 data.2.2).mpr
            ⟨hdata.2.1, hdata.2.2⟩)

/-- The certified Gaussian matrices are the sparse Gaussian matrices of the input. -/
@[simp] theorem certifiedGaussianMatrices_val
    {d : ℕ} (P : Presentation d)
    (input : CertifiedSparseMatrixData P) :
    ((certifiedGaussianMatrices P input).1.val,
      (certifiedGaussianMatrices P input).2.val) =
        (sparseGaussianMatricesProgram P).run
          input.val := rfl

/-- If the vertex list is `range (2m)`, the first certified matrix has the rows of the wire sparse
    quadratic matrix. -/
theorem certifiedGaussianMatrices_wire_rows
    {d : ℕ} (P : Presentation d)
    (input : CertifiedSparseMatrixData P)
    {m : ℕ}
    (hvertices : input.val.1 = List.range (2 * m)) :
    (certifiedGaussianMatrices P input).1.val =
      presentationMatrixRows
        (sparseQuadraticMatrix m input.val.2.2) := by
  have hval := congrArg Prod.fst
    (certifiedGaussianMatrices_val P input)
  simp only at hval
  rw [hval, sparseGaussianMatricesProgram_run,
    hvertices]
  exact numericSkewRows_range_eq_sparseQuadraticMatrix
    m input.val.2.2

/-- If the vertex list is `range (2m)`, the second certified matrix has the rows of the sum of the
    two sparse quadratic matrices. -/
theorem certifiedGaussianMatrices_total_rows
    {d : ℕ} (P : Presentation d)
    (input : CertifiedSparseMatrixData P)
    {m : ℕ}
    (hvertices : input.val.1 = List.range (2 * m)) :
    (certifiedGaussianMatrices P input).2.val =
      presentationMatrixRows
        (sparseQuadraticMatrix m input.val.2.1 +
          sparseQuadraticMatrix m input.val.2.2) := by
  have hval := congrArg Prod.snd
    (certifiedGaussianMatrices_val P input)
  simp only at hval
  rw [hval, sparseGaussianMatricesProgram_run,
    hvertices, ← sparseQuadraticMatrix_append]
  exact numericSkewRows_range_eq_sparseQuadraticMatrix
    m (input.val.2.1 ++ input.val.2.2)

/-- Standard TM2 producer with exactly the same bytes as the raw
matrix compiler. -/
noncomputable def certifiedGaussianMatricesProgram
    {d : ℕ} (P : Presentation d) :
    Program
      (CertifiedSparseMatrixData P)
      (PresentedSkewEvenRows P ×
        PresentedSkewEvenRows P)
      (certifiedSparseMatrixDataEncoding P)
      (prodBitEncoding
        (presentedSkewEvenRowsEncoding P)
        (presentedSkewEvenRowsEncoding P)) where
  run := certifiedGaussianMatrices P
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := Subtype.val)
      (rawFunction :=
        (sparseGaussianMatricesProgram P).run)
      (function := certifiedGaussianMatrices P)
      (raw := (sparseGaussianMatricesProgram P).outputSize)
    · intro input
      rfl
    · intro input
      change (prodBitEncoding
          (presentationNumericMatrixEncoding P)
          (presentationNumericMatrixEncoding P)).encode
            ((sparseGaussianMatricesProgram P).run
              input.val) =
        (prodBitEncoding
          (presentationNumericMatrixEncoding P)
          (presentationNumericMatrixEncoding P)).encode
            (((certifiedGaussianMatrices P input).1.val,
              (certifiedGaussianMatrices P input).2.val))
      rw [certifiedGaussianMatrices_val]
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := Subtype.val)
      (rawFunction :=
        (sparseGaussianMatricesProgram P).run)
      (function := certifiedGaussianMatrices P)
      (raw := (sparseGaussianMatricesProgram P).polytime)
    · intro input
      rfl
    · intro input
      change (prodBitEncoding
          (presentationNumericMatrixEncoding P)
          (presentationNumericMatrixEncoding P)).encode
            ((sparseGaussianMatricesProgram P).run
              input.val) =
        (prodBitEncoding
          (presentationNumericMatrixEncoding P)
          (presentationNumericMatrixEncoding P)).encode
            (((certifiedGaussianMatrices P input).1.val,
              (certifiedGaussianMatrices P input).2.val))
      rw [certifiedGaussianMatrices_val]

/-- The certified matrices program computes the certified Gaussian matrices. -/
@[simp] theorem certifiedGaussianMatricesProgram_run
    {d : ℕ} (P : Presentation d)
    (input : CertifiedSparseMatrixData P) :
    (certifiedGaussianMatricesProgram P).run input =
      certifiedGaussianMatrices P input := rfl

end SymPlGH.Bridge.Gaussian
