module

public import SymPlGH.Core.Finite.FiniteLaurentRowClearing
public import SymPlGH.Core.Finite.FinitePolynomialMatrixSpecialization

/-!
# Symbolic cross minors of a cleared Laurent table

With nonzero phase coefficients, a symbolic cross minor vanishes
exactly when both its phase products and its integer-exponent sums
agree. The common clearing shift cancels from the exponent test.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

variable {K τ : Type*} [Field K] [Fintype τ] {q : ℕ}

/-- The nonnegative exponent vector of one cleared Laurent entry. -/
def finiteLaurentClearedExponent
    (exponent : Fin q → Fin q → τ → ℤ)
    (i j : Fin q) : τ →₀ ℕ :=
  Finsupp.indicator Finset.univ
    (fun t _ => (exponent i j t +
      (finiteLaurentRowShift exponent t : ℤ)).toNat)

/-- The cleared exponent at `(i, j, t)` is the natural number `exponent i j t + rowShift t`. -/
@[simp] theorem finiteLaurentClearedExponent_apply
    (exponent : Fin q → Fin q → τ → ℤ)
    (i j : Fin q) (t : τ) :
    finiteLaurentClearedExponent exponent i j t =
      (exponent i j t +
        (finiteLaurentRowShift exponent t : ℤ)).toNat := by
  classical
  simp [finiteLaurentClearedExponent]

end SymPlGH
