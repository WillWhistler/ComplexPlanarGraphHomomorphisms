module

public import SymPlGH.Bridge.Gaussian.GaussianCertifiedMatrixProgram
public import SymPlGH.Statement.FieldListProductProgram

/-!
The sparse Gaussian Pfaffian evaluator: a program making two exact Pfaffian queries and two
fixed-field multiplications, which returns the signed Berezin matrix expression exactly.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Algorithm.Pfaffian.Gaussian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open scoped Classical

noncomputable abbrev scalarsEncoding
    {d : ℕ} (P : Presentation d) :=
  listBitEncoding P.bitEncoding
noncomputable abbrev packetEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding (certifiedSparseMatrixDataEncoding P)
    (scalarsEncoding P)

/-- Two exact Pfaffian queries and two fixed-field multiplications,
after the physical sparse-matrix compiler. -/
noncomputable def sparseGaussianPfaffianProgram
    {d : ℕ} (P : Presentation d) :
    Program
      (CertifiedSparseMatrixData P × List P.K)
      P.K
      (packetEncoding P)
      P.bitEncoding := by
  let inputMatrices := projectFirst
    (certifiedSparseMatrixDataEncoding P)
    (scalarsEncoding P)
  let scalarList := projectSecond
    (certifiedSparseMatrixDataEncoding P)
    (scalarsEncoding P)
  let matrices :=
    (certifiedGaussianMatricesProgram P).comp
      inputMatrices
  let wire := (projectFirst
    (presentedSkewEvenRowsEncoding P)
    (presentedSkewEvenRowsEncoding P)).comp
      matrices
  let total := (projectSecond
    (presentedSkewEvenRowsEncoding P)
    (presentedSkewEvenRowsEncoding P)).comp
      matrices
  let wireValue :=
    (certifiedPresentedPfaffianFoldProgram P).comp wire
  let totalValue :=
    (certifiedPresentedPfaffianFoldProgram P).comp total
  let scalarValue := P.fieldListProduct.comp scalarList
  let firstProduct :=
    P.multiplicationProgram.comp
      (scalarValue.fanout wireValue)
  exact P.multiplicationProgram.comp
    (firstProduct.fanout totalValue)

/-- The sparse Pfaffian program multiplies the product of the scalars by the presented Pfaffian. -/
@[simp] theorem sparseGaussianPfaffianProgram_run
    {d : ℕ} (P : Presentation d)
    (input : CertifiedSparseMatrixData P)
    (scalars : List P.K) :
    (sparseGaussianPfaffianProgram P).run
      (input, scalars) =
      (scalars.prod *
        (certifiedPresentedPfaffianFoldProgram P).run
          (certifiedGaussianMatrices P input).1) *
        (certifiedPresentedPfaffianFoldProgram P).run
          (certifiedGaussianMatrices P input).2 := by
  simp [sparseGaussianPfaffianProgram]

private theorem certifiedPfaffian_of_rows
    {d : ℕ} (P : Presentation d)
    {m : ℕ}
    (rows : PresentedSkewEvenRows P)
    (matrix : Matrix (Fin (2 * m))
      (Fin (2 * m)) P.K)
    (hrows : rows.val = presentationMatrixRows matrix)
    (hskew : ∀ i j, matrix j i = -matrix i j) :
    (certifiedPresentedPfaffianFoldProgram P).run
      rows = pfaffian matrix := by
  have heq : rows =
      ⟨presentationMatrixRows matrix,
        ⟨m, matrix, rfl, hskew⟩⟩ :=
    Subtype.ext hrows
  rw [heq]
  exact certifiedPresentedPfaffianFoldProgram_eq_pfaffian
    P matrix hskew

/-- The program returns the signed Berezin matrix expression exactly.
The two Pfaffians use the same supplied mode order. -/
theorem sparseGaussianPfaffianProgram_eq_formula
    {d : ℕ} (P : Presentation d)
    (input : CertifiedSparseMatrixData P)
    (scalars : List P.K)
    {m : ℕ}
    (hvertices : input.val.1 = List.range (2 * m)) :
    (sparseGaussianPfaffianProgram P).run
      (input, scalars) =
      (scalars.prod *
        pfaffian
          (sparseQuadraticMatrix m input.val.2.2)) *
        pfaffian
          (sparseQuadraticMatrix m input.val.2.1 +
            sparseQuadraticMatrix m input.val.2.2) := by
  rw [sparseGaussianPfaffianProgram_run]
  have hoff := input.property
  have hwire := certifiedPfaffian_of_rows
    P (certifiedGaussianMatrices P input).1
      (sparseQuadraticMatrix m input.val.2.2)
      (certifiedGaussianMatrices_wire_rows
        P input hvertices)
      (sparseQuadraticMatrix_skew
        m input.val.2.2
          (by
            obtain ⟨_, _, _, h⟩ := hoff
            exact h))
  have htotal := certifiedPfaffian_of_rows
    P (certifiedGaussianMatrices P input).2
      (sparseQuadraticMatrix m input.val.2.1 +
        sparseQuadraticMatrix m input.val.2.2)
      (certifiedGaussianMatrices_total_rows
        P input hvertices)
      (by
        intro i j
        rw [← sparseQuadraticMatrix_append]
        apply sparseQuadraticMatrix_skew
        obtain ⟨_, _, hl, hr⟩ := hoff
        exact (edgeListOffDiagonal_append
          input.val.2.1 input.val.2.2).mpr
            ⟨hl, hr⟩)
  rw [hwire, htotal]

end SymPlGH.Bridge.Gaussian
