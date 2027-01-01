module

public import SymPlGH.Core.AffineRealExponentialPowers
public import Mathlib.Data.Matrix.Mul

/-!
# Real entrywise logarithms of an affine Hadamard family

Entrywise exponentiation sends addition to the Hadamard product.
The affine closure of the integral powers of a positive point
contains all its real powers, so the logarithms form a real
linear space.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped Matrix

variable {I : Type}

/-- Exponentiate the entries of a real matrix and embed the
result in complex affine coordinates. -/
def entrywiseExpTuple (A : Matrix I I ℝ) (p : I × I) : ℂ :=
  (Real.exp (A p.1 p.2) : ℂ)

variable [Fintype I]

/-- Real logarithms of the positive points of a closed Hadamard
family through the all-ones tuple. -/
def affineEntrywiseLogSpace
    (S : Set (I × I → ℂ)) (ones : (1 : I × I → ℂ) ∈ polynomialClosure S)
    (parallel : ∀ A ∈ polynomialClosure S, ∀ B ∈ polynomialClosure S, A * B ∈ polynomialClosure S) :
    Submodule ℝ (Matrix I I ℝ) where
  carrier := entrywiseExpTuple ⁻¹' polynomialClosure S
  zero_mem' := by
    change entrywiseExpTuple (0 : Matrix I I ℝ) ∈ polynomialClosure S
    convert ones using 1
    funext p
    simp only [entrywiseExpTuple, Matrix.zero_apply, Real.exp_zero, Complex.ofReal_one, Pi.one_apply]
  add_mem' {A B} a b := by
    change entrywiseExpTuple (A + B) ∈ polynomialClosure S
    have equal : entrywiseExpTuple (A + B) = entrywiseExpTuple A * entrywiseExpTuple B := by
      funext p
      simp only [entrywiseExpTuple, Matrix.add_apply, Real.exp_add, Complex.ofReal_mul, Pi.mul_apply]
    rw [equal]
    exact parallel _ a _ b
  smul_mem' t A a := by
    change entrywiseExpTuple (t • A) ∈ polynomialClosure S
    have power (n : ℕ) : entrywiseExpTuple A ^ n ∈ polynomialClosure S := by
      induction n with
      | zero => simpa only [pow_zero] using ones
      | succ n ih =>
        rw [pow_succ]
        exact parallel _ ih _ a
    apply exp_real_mul_mem_polynomialClosure_of_nat S (fun p => A p.1 p.2)
    intro n
    have equal : (fun p : I × I => (Real.exp ((n : ℝ) * A p.1 p.2) : ℂ)) =
        entrywiseExpTuple A ^ n := by
      funext p
      simp only [entrywiseExpTuple, Pi.pow_apply, Real.exp_natCast_mul, Complex.ofReal_pow]
    rw [equal]
    exact power n

end SymPlGH
