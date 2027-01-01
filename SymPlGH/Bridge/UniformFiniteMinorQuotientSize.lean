module

public import SymPlGH.Bridge.UniformMatrixMinorQuotientSize

/-!
# Uniform original-minor bounds with arbitrary finite index types

Schur profiles use nested sum types for eliminated vertices. Reindexing
a square minor by a finite equivalence leaves its determinant unchanged.
This transports the `Fin`-indexed uniform size bound to
the actual selected minors produced by the adaptive-prefix algebra.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity

/-- A quotient of selected minors is bounded by a uniform polynomial. -/
theorem selectedFiniteMinorQuotient_size_le_uniformPolynomial
    {d : ℕ} (P : Presentation d)
    {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (n : ℕ)
    (hfirst : Fintype.card ι ≤ n)
    (hsecond : Fintype.card κ ≤ n)
    (M : Matrix (Fin n) (Fin n) P.K)
    (firstRows firstColumns : ι → Fin n)
    (secondRows secondColumns : κ → Fin n) :
    P.bitEncoding.size
      ((M.submatrix firstRows firstColumns).det /
        (M.submatrix secondRows secondColumns).det) ≤
      (uniformMinorQuotientPolynomial P).eval
        ((presentationDeterminantMatrixEncoding P n).size M) := by
  let firstEquiv : Fin (Fintype.card ι) ≃ ι :=
    (Fintype.equivFin ι).symm
  let secondEquiv : Fin (Fintype.card κ) ≃ κ :=
    (Fintype.equivFin κ).symm
  have hfirstDet :
      (M.submatrix firstRows firstColumns).det =
        (show Matrix (Fin (Fintype.card ι))
          (Fin (Fintype.card ι)) P.K from
          fun i j => M
            (firstRows (firstEquiv i))
            (firstColumns (firstEquiv j))).det := by
    calc
      (M.submatrix firstRows firstColumns).det =
          ((M.submatrix firstRows firstColumns).submatrix
            firstEquiv firstEquiv).det :=
        (Matrix.det_submatrix_equiv_self firstEquiv
          (M.submatrix firstRows firstColumns)).symm
      _ = _ := by
        congr 1
  have hsecondDet :
      (M.submatrix secondRows secondColumns).det =
        (show Matrix (Fin (Fintype.card κ))
          (Fin (Fintype.card κ)) P.K from
          fun i j => M
            (secondRows (secondEquiv i))
            (secondColumns (secondEquiv j))).det := by
    calc
      (M.submatrix secondRows secondColumns).det =
          ((M.submatrix secondRows secondColumns).submatrix
            secondEquiv secondEquiv).det :=
        (Matrix.det_submatrix_equiv_self secondEquiv
          (M.submatrix secondRows secondColumns)).symm
      _ = _ := by
        congr 1
  rw [hfirstDet, hsecondDet]
  exact selectedMinorQuotient_size_le_uniformPolynomial
    P n (Fintype.card ι) (Fintype.card κ)
      hfirst hsecond M
      (firstRows ∘ firstEquiv)
      (firstColumns ∘ firstEquiv)
      (secondRows ∘ secondEquiv)
      (secondColumns ∘ secondEquiv)

end SymPlGH.Bridge
