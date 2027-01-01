module

public import SymPlGH.Bridge.SchurProfileEntrySize
public import SymPlGH.Bridge.BoundedFieldProductSize

/-!
# Uniform size of signed adaptive Pfaffian pivot factors

Each physical step multiplies the accumulator by either the chosen
Schur entry or its negative. The original-minor bound controls the
entry, and the fixed-presentation negation program controls the other
sign. One polynomial works for all successful prefix profiles.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity
open SymPlGH.Algorithm.Pfaffian

noncomputable def signedPivotNegationPolynomial
    {d : ℕ} (P : Presentation d) : Polynomial ℕ :=
  Classical.choose
    P.negationProgram.outputSize.exists_polynomial_majorant

/-- The polynomial bound on the size of the signed Pfaffian pivot factors. -/
noncomputable def signedSchurPivotSizePolynomial
    {d : ℕ} (P : Presentation d) : Polynomial ℕ :=
  uniformMinorQuotientPolynomial P +
    (signedPivotNegationPolynomial P).comp
      (uniformMinorQuotientPolynomial P)

/-- The signed pivots of a Schur profile are bounded by a uniform polynomial. -/
theorem PfaffianSchurProfile.signed_pivot_size_le_uniformPolynomial
    {d : ℕ} (P : Presentation d)
    {N k m : ℕ}
    {original : Matrix (Fin (2 * N))
      (Fin (2 * N)) P.K}
    {current : Matrix (Fin (2 * m))
      (Fin (2 * m)) P.K}
    (profile : PfaffianSchurProfile N k m
      original current)
    (row column : Fin (2 * m))
    (positive : Bool) :
    P.bitEncoding.size
      (if positive then current row column
       else -(current row column)) ≤
      (signedSchurPivotSizePolynomial P).eval
        ((presentationNumericMatrixEncoding P).size
          (presentationMatrixRows original)) := by
  let W := (presentationNumericMatrixEncoding P).size
    (presentationMatrixRows original)
  let Q := uniformMinorQuotientPolynomial P
  let R := signedPivotNegationPolynomial P
  have hentry :
      P.bitEncoding.size (current row column) ≤
        Q.eval W :=
    PfaffianSchurProfile.current_entry_size_le_physicalRows
      P profile row column
  have hneg0 :=
    (Classical.choose_spec
      P.negationProgram.outputSize.exists_polynomial_majorant)
      (current row column)
  have hnegBase :
      P.bitEncoding.size (-(current row column)) ≤
        R.eval (P.bitEncoding.size
          (current row column)) := by
    simpa [R, signedPivotNegationPolynomial,
      P.negationProgram_run] using hneg0
  have hneg :
      P.bitEncoding.size (-(current row column)) ≤
        R.eval (Q.eval W) :=
    hnegBase.trans
      ((polynomial_eval_mono R) hentry)
  have hbudget :
      (signedSchurPivotSizePolynomial P).eval W =
        Q.eval W + R.eval (Q.eval W) := by
    simp only [signedSchurPivotSizePolynomial,
      Polynomial.eval_add, Polynomial.eval_comp]
    rfl
  cases positive with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hbudget]
      omega
  | true =>
      simp only [↓reduceIte]
      rw [hbudget]
      omega

end SymPlGH.Bridge
