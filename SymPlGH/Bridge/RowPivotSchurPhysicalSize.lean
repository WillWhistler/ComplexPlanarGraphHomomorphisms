module

public import SymPlGH.Bridge.RowPivotSchurProfileSize
public import SymPlGH.Problem.PresentationMatrixEncodingBridge
public import SymPlGH.Complexity.PolynomialBound

/-!
# Physical size of an ordinary row-pivot Schur residual

The compact interpolation builder ultimately has to run over nested
framed rows. A Schur profile bounds every residual field entry by a
minor quotient of one original square matrix. This file converts that
pointwise bound into an encoded bound on the *whole* residual row list.
The bound uses the original input word, even after arbitrarily many
successful pivots. Constructing a physical fold whose states carry
these profiles is a separate step.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity

/-- Every physical residual entry has a uniform size bound in the
original nested-row word. -/
theorem RowPivotSchurProfile.current_entry_size_le_physicalRows
    {d : ℕ} (P : Presentation d)
    {n m : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {original : Matrix (Fin n) (Fin n) P.K}
    {current : Matrix (Fin m) (Fin m) P.K}
    (profile : RowPivotSchurProfile (ι := ι) original current)
    (row column : Fin m) :
    P.bitEncoding.size (current row column) ≤
      (uniformMinorQuotientPolynomial P).eval
        ((presentationNumericMatrixEncoding P).size
          (presentationMatrixRows original)) := by
  rw [← presentationDeterminantMatrixEncoding_size_eq_rows]
  exact profile.current_entry_size_le_uniformPolynomial P row column

end SymPlGH.Bridge
