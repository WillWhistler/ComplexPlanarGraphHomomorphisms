module

public import SymPlGH.Bridge.PositiveWordActionMatrixFormula
public import SymPlGH.Bridge.BoundedFieldProductSize

/-!
# Explicit bit bound for presented-field matrix-vector output

A matrix row of bounded exact-field entries acts on an arbitrary
input vector by a finite sum of two-factor products. The
variable-product and field-list-sum height bounds give an explicit
output-bit bound. The matrix dimension may vary; it remains visible
in the formula and can later be bounded by the unary degree.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A two-factor exact-field product has bit size controlled by the
two input words and the fixed presentation cost. -/
private theorem PresentedProduct_size_le
    {d : ℕ} (P : Presentation d)
    (x y : P.K) (X Y : ℕ)
    (hx : P.bitEncoding.size x ≤ X)
    (hy : P.bitEncoding.size y ≤ Y) :
    P.bitEncoding.size (x * y) ≤
      P.variableProductCost * (X + Y + 3) := by
  have h := P.variableListProduct_size_le [x, y]
  simp only [List.prod_cons, List.prod_nil, mul_one,
    listEncodingTokenCount] at h
  have hcost := P.variableProductCost_pos
  nlinarith

/-- If every matrix entry and input-vector entry has a supplied bit
bound, each matrix-vector output entry has the displayed polynomial
bit bound. The field presentation is fixed; the matrix index type
may vary with an outer unary parameter. -/
theorem presentedMatrix_mulVec_entry_size_le
    {d : ℕ} (P : Presentation d)
    {I : Type} [Fintype I] [DecidableEq I]
    (M : Matrix I I P.K) (v : I → P.K)
    (matrixBound vectorBound : ℕ)
    (hmatrix : ∀ i j,
      P.bitEncoding.size (M i j) ≤ matrixBound)
    (hvector : ∀ j,
      P.bitEncoding.size (v j) ≤ vectorBound)
    (i : I) :
    P.bitEncoding.size (Matrix.mulVec M v i) ≤
      2 * (P.dimension *
        (3 * P.bitEncoding.size 0 +
          9 * (1 + Fintype.card I *
            (P.variableProductCost *
              (matrixBound + vectorBound + 3) + 1)) + 4) + 1) := by
  classical
  let indices := (Finset.univ : Finset I).toList
  let terms := indices.map (fun j => M i j * v j)
  have hterms : listEncodingTokenCount P.bitEncoding terms ≤
      1 + Fintype.card I *
        (P.variableProductCost *
          (matrixBound + vectorBound + 3) + 1) := by
    have hsize : ∀ term ∈ terms,
        P.bitEncoding.size term ≤
          P.variableProductCost *
            (matrixBound + vectorBound + 3) := by
      intro term hterm
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hterm
      exact PresentedProduct_size_le P
        (M i j) (v j) matrixBound vectorBound
        (hmatrix i j) (hvector j)
    have h := listEncodingTokenCount_le_of_each_size
      P.bitEncoding terms
      (P.variableProductCost *
        (matrixBound + vectorBound + 3)) hsize
    simpa [indices, terms] using h
  have hsum : Matrix.mulVec M v i = terms.sum := by
    simp [terms, indices, Matrix.mulVec, dotProduct,
      ← Finset.sum_toList]
  have h := P.fieldSumFold_size_le 0 terms
  rw [← List.sum_eq_foldl, ← hsum] at h
  nlinarith

end SymPlGH.Bridge
