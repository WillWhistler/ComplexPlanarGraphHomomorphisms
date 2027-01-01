module

public import SymPlGH.Core.ComplexNormalizedGram
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Tactic
public import Mathlib.Algebra.MvPolynomial.Polynomial

/-!
# Clearing integer exponents in a finite row table

A fixed finite Laurent-monomial table has a common nonnegative shift
in every parameter. Multiplying every row by the corresponding
nonzero monomial gives a polynomial table. The normalized Gram table
is unchanged at every nonzero parameter tuple.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

variable {K τ : Type*} [Field K] [Fintype τ] {q r : ℕ}

/-- A finite table of coefficient times Laurent monomial entries. -/
def finiteLaurentRowTable
    (phase : Fin q → Fin r → K)
    (exponent : Fin q → Fin r → τ → ℤ)
    (z : τ → K) (i : Fin q) (j : Fin r) : K :=
  phase i j * ∏ t, z t ^ exponent i j t

/-- An explicit uniform bound for every negative exponent in the
finite table. -/
def finiteLaurentRowShift
    (exponent : Fin q → Fin r → τ → ℤ) (t : τ) : ℕ :=
  ∑ pair : Fin q × Fin r, (exponent pair.1 pair.2 t).natAbs

omit [Fintype τ] in
/-- The row-cleared Laurent exponents are nonnegative. -/
theorem finiteLaurentRowShift_nonneg
    (exponent : Fin q → Fin r → τ → ℤ)
    (i : Fin q) (j : Fin r) (t : τ) :
    0 ≤ exponent i j t + (finiteLaurentRowShift exponent t : ℤ) := by
  have hle : (exponent i j t).natAbs ≤
      finiteLaurentRowShift exponent t := by
    simpa [finiteLaurentRowShift] using
      (Finset.single_le_sum_of_canonicallyOrdered
        (f := fun pair : Fin q × Fin r =>
          (exponent pair.1 pair.2 t).natAbs)
        (s := Finset.univ) (Finset.mem_univ (i, j)))
  omega

/-- The polynomial table obtained by one common Laurent shift. -/
def finiteLaurentClearedPolynomial
    (phase : Fin q → Fin r → K)
    (exponent : Fin q → Fin r → τ → ℤ)
    (i : Fin q) (j : Fin r) : MvPolynomial τ K :=
  MvPolynomial.C (phase i j) *
    ∏ t : τ, MvPolynomial.X t ^
      (exponent i j t + (finiteLaurentRowShift exponent t : ℤ)).toNat

/-- The common nonzero monomial used to clear every table entry. -/
def finiteLaurentClearingScalar
    (exponent : Fin q → Fin r → τ → ℤ)
    (z : τ → K) : K :=
  ∏ t, z t ^ finiteLaurentRowShift exponent t

/-- The clearing scalar of a Laurent-monomial table at a point with nonzero coordinates is nonzero. -/
theorem finiteLaurentClearingScalar_ne_zero
    (exponent : Fin q → Fin r → τ → ℤ)
    (z : τ → K) (hz : ∀ t, z t ≠ 0) :
    finiteLaurentClearingScalar exponent z ≠ 0 := by
  unfold finiteLaurentClearingScalar
  exact Finset.prod_ne_zero_iff.mpr
    (fun t _ => pow_ne_zero _ (hz t))

/-- Evaluating the polynomial table is a common row scaling of the
Laurent table at any tuple of nonzero parameter values. -/
theorem finiteLaurentClearedPolynomial_eval
    (phase : Fin q → Fin r → K)
    (exponent : Fin q → Fin r → τ → ℤ)
    (z : τ → K) (hz : ∀ t, z t ≠ 0)
    (i : Fin q) (j : Fin r) :
    MvPolynomial.eval z
        (finiteLaurentClearedPolynomial phase exponent i j) =
      finiteLaurentClearingScalar exponent z *
        finiteLaurentRowTable phase exponent z i j := by
  classical
  have hpow (t : τ) :
      z t ^ (exponent i j t +
          (finiteLaurentRowShift exponent t : ℤ)).toNat =
        z t ^ finiteLaurentRowShift exponent t *
          z t ^ exponent i j t := by
    have hnonneg := finiteLaurentRowShift_nonneg exponent i j t
    calc
      z t ^ (exponent i j t +
          (finiteLaurentRowShift exponent t : ℤ)).toNat =
          z t ^ (((exponent i j t +
            (finiteLaurentRowShift exponent t : ℤ)).toNat : ℤ)) :=
        (zpow_natCast ..).symm
      _ = z t ^ (exponent i j t +
          (finiteLaurentRowShift exponent t : ℤ)) := by
        rw [Int.toNat_of_nonneg hnonneg]
      _ = z t ^ exponent i j t *
          z t ^ (finiteLaurentRowShift exponent t : ℤ) :=
        zpow_add₀ (hz t) _ _
      _ = z t ^ finiteLaurentRowShift exponent t *
          z t ^ exponent i j t := by
        rw [zpow_natCast]
        ring
  have hprod :
      (∏ t : τ, z t ^ (exponent i j t +
          (finiteLaurentRowShift exponent t : ℤ)).toNat) =
        (∏ t : τ, z t ^ finiteLaurentRowShift exponent t) *
          (∏ t : τ, z t ^ exponent i j t) := by
    calc
      _ = ∏ t : τ,
          z t ^ finiteLaurentRowShift exponent t *
            z t ^ exponent i j t := by
        apply Finset.prod_congr rfl
        intro t _
        exact hpow t
      _ = _ := Finset.prod_mul_distrib
  simp only [finiteLaurentClearedPolynomial, map_mul,
    MvPolynomial.eval_C, map_prod, map_pow, MvPolynomial.eval_X,
    finiteLaurentClearingScalar, finiteLaurentRowTable]
  rw [hprod]
  ring

/-- The common Laurent clearing scalar multiplies the entire matrix,
including when the two shores have different sizes. -/
theorem finiteLaurentClearedMatrix_eval
    (phase : Fin q → Fin r → K)
    (exponent : Fin q → Fin r → τ → ℤ)
    (z : τ → K) (hz : ∀ t, z t ≠ 0) :
    (Matrix.of (finiteLaurentClearedPolynomial phase exponent)).map (MvPolynomial.eval z) =
      finiteLaurentClearingScalar exponent z • Matrix.of (finiteLaurentRowTable phase exponent z) := by
  funext i j
  exact finiteLaurentClearedPolynomial_eval phase exponent z hz i j

end SymPlGH
