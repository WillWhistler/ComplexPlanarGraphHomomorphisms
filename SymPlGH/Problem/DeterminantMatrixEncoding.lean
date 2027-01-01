module

public import SymPlGH.Problem.DeterminantFieldFactorHeight
public import SymPlGH.Encoding.FinitePi

/-!
# Encoded input-size bound for fixed-field determinants

The doubly framed Boolean matrix word contains every encoded field
entry and enough framing to pay for the dimension. Thus the exact
determinant answer has a size bound depending on only that word length.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Statement
open scoped Classical

/-- The bit encoding of `Matrix (Fin n) (Fin n) P.K`. -/
noncomputable def presentationDeterminantMatrixEncoding
    {d : ℕ} (P : Presentation d) (n : ℕ) :
    BitEncoding (Matrix (Fin n) (Fin n) P.K) :=
  finitePiBitEncoding (fun _ : Fin n =>
    finitePiBitEncoding (fun _ : Fin n => P.bitEncoding))

/-- Each matrix entry is bounded by the encoding size. -/
theorem presentationDeterminant_matrixEntry_size_le_encodingSize
    {d : ℕ} (P : Presentation d) (n : ℕ)
    (M : Matrix (Fin n) (Fin n) P.K)
    (i j : Fin n) :
    P.bitEncoding.size (M i j) ≤
      (presentationDeterminantMatrixEncoding P n).size M := by
  have hinner := finitePiBitEncoding_entry_size_le
    (fun _ : Fin n => P.bitEncoding) (M i) j
  have houter := finitePiBitEncoding_entry_size_le
    (fun _ : Fin n =>
      finitePiBitEncoding (fun _ : Fin n => P.bitEncoding)) M i
  exact hinner.trans houter

/-- The matrix input size is at most the encoding size. -/
theorem presentationDeterminantMatrixInputSize_le_encodingSize
    {d : ℕ} (P : Presentation d) (n : ℕ)
    (M : Matrix (Fin n) (Fin n) P.K) :
    presentationDeterminantMatrixInputSize P n M ≤
      (presentationDeterminantMatrixEncoding P n).size M := by
  unfold presentationDeterminantMatrixInputSize
  apply Finset.sup_le
  intro ij _
  exact presentationDeterminant_matrixEntry_size_le_encodingSize
    P n M ij.1 ij.2

/-- The matrix dimension is bounded by the encoding size. -/
theorem presentationDeterminant_dimension_le_encodingSize
    {d : ℕ} (P : Presentation d) (n : ℕ)
    (M : Matrix (Fin n) (Fin n) P.K) :
    n ≤ (presentationDeterminantMatrixEncoding P n).size M := by
  exact finitePiBitEncoding_indexCount_le_size
    (fun _ : Fin n =>
      finitePiBitEncoding (fun _ : Fin n => P.bitEncoding)) M

/-- The encoded determinant is bounded by the matrix word budget. -/
theorem encodeValue_determinant_length_le_matrixWordBudget
    {d : ℕ} (P : Presentation d) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) P.K) :
    (encodeValue P M.det).length ≤
      presentationDeterminantOutputBudgetBySize P
        ((presentationDeterminantMatrixEncoding P n).size M)
        ((presentationDeterminantMatrixEncoding P n).size M) := by
  let W := (presentationDeterminantMatrixEncoding P n).size M
  have hn : n ≤ W :=
    presentationDeterminant_dimension_le_encodingSize P n M
  have hentry : presentationDeterminantMatrixInputSize P n M ≤ W :=
    presentationDeterminantMatrixInputSize_le_encodingSize P n M
  have houtput := encodeValue_determinant_length_le_inputBudget P M
  rw [presentationDeterminantInputOutputBudget_eq_bySize] at houtput
  exact houtput.trans
    (presentationDeterminantOutputBudgetBySize_mono P hn hentry)

end SymPlGH.Problem
