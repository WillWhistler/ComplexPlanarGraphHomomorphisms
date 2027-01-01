module

public import SymPlGH.Problem.DeterminantMatrixEncoding
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Polynomial output certificate for exact fixed-field determinants

The polynomial bounds the exact field-coordinate output word of a
determinant in the size of the doubly framed input matrix word. The
determinant need not be computed by its factorial expansion.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Statement
open scoped Classical

private theorem natSize_le_self_add_one (n : ℕ) :
    Nat.size n ≤ n + 1 := by
  have h := encodeNat_length_le_self_add_one n
  have hsize : (encodeNat n).length = Nat.size n := by
    simpa [encodeNat_length, natBitEncoding_size] using
      (natBitEncoding_size_eq_natSize n)
  rwa [hsize] at h

/-- The output budget of a determinant in terms of the input word size. -/
noncomputable def presentationDeterminantWordPolynomialBudget
    {d : ℕ} (P : Presentation d) (wordSize : ℕ) : ℕ :=
  let A := presentationDeterminantSignHeightSize P + wordSize + 2
  let T := 2 + Nat.size
      (P.coordinateHeight (P.coordinates (1 : P.K))) +
    P.dimension * (P.dimension *
      (A + Nat.size P.matrixBasisHeight +
        Nat.size P.structureHeight + 5) + 4)
  let N := 1 + (2 + wordSize ^ 2) *
    P.dimension ^ 2 + P.dimension
  let numSize := 3 + (N + 1) * T
  let denSize := 1 + N * T
  2 + P.dimension * (5 + 2 *
    (wordSize * (wordSize + 1) + numSize +
      (wordSize + 1) * (Nat.size P.dimension + numSize) +
      (wordSize + 2) * denSize + 8))

/-- The output budget is bounded by the word polynomial. -/
theorem presentationDeterminantOutputBudgetBySize_le_wordPolynomial
    {d : ℕ} (P : Presentation d) (wordSize : ℕ) :
    presentationDeterminantOutputBudgetBySize P wordSize wordSize ≤
      presentationDeterminantWordPolynomialBudget P wordSize := by
  dsimp only [presentationDeterminantOutputBudgetBySize,
    presentationDeterminantWordPolynomialBudget]
  gcongr
  exact natSize_le_self_add_one wordSize

/-- A genuine polynomial in the complete input word length. -/
noncomputable def presentationDeterminantOutputPolynomial
    {d : ℕ} (P : Presentation d) : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  let dim : Polynomial ℕ := Polynomial.C P.dimension
  let A := Polynomial.C
    (presentationDeterminantSignHeightSize P + 2) + X
  let T := Polynomial.C
      (2 + Nat.size (P.coordinateHeight (P.coordinates (1 : P.K)))) +
    dim * (dim * (A + Polynomial.C
      (Nat.size P.matrixBasisHeight +
        Nat.size P.structureHeight + 5)) + 4)
  let N := 1 + (2 + X ^ 2) * dim ^ 2 + dim
  let numSize := 3 + (N + 1) * T
  let denSize := 1 + N * T
  2 + dim * (5 + 2 *
    (X * (X + 1) + numSize +
      (X + 1) * (Polynomial.C (Nat.size P.dimension) + numSize) +
      (X + 2) * denSize + 8))

/-- The determinant output polynomial at a word size is the determinant word polynomial budget at
    that size. -/
theorem presentationDeterminantOutputPolynomial_eval
    {d : ℕ} (P : Presentation d) (wordSize : ℕ) :
    (presentationDeterminantOutputPolynomial P).eval wordSize =
      presentationDeterminantWordPolynomialBudget P wordSize := by
  simp [presentationDeterminantOutputPolynomial,
    presentationDeterminantWordPolynomialBudget]
  ring; simp

/-- The encoded length of the determinant of a matrix is bounded by a fixed polynomial in the
    matrix size and entry sizes. -/
theorem encodeValue_determinant_length_le_polynomial_eval
    {d : ℕ} (P : Presentation d) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) P.K) :
    (encodeValue P M.det).length ≤
      (presentationDeterminantOutputPolynomial P).eval
        ((presentationDeterminantMatrixEncoding P n).size M) := by
  rw [presentationDeterminantOutputPolynomial_eval]
  exact (encodeValue_determinant_length_le_matrixWordBudget P M).trans
    (presentationDeterminantOutputBudgetBySize_le_wordPolynomial P _)

end SymPlGH.Problem
