module

public import SymPlGH.Core.BoundedMonomialExecutableSplits

/-!
# Finite-factor convolution of linear-form powers

The coefficient program here folds the executable bounded split grid
over a list of linear-form powers. Its exactness theorem identifies the
result with the corresponding polynomial coefficient whenever the
requested exponent is coordinatewise bounded by `n`. This is a
field-level program, without a standard TM2 compiler or bit-cost proofs
for its field arithmetic.
-/

@[expose] public section

namespace SymPlGH

variable {C F : Type} [Fintype C] [DecidableEq C] [Field F]

/-- The symbolic product whose coefficient the executable fold
computes. A factor is a linear-form coefficient row and its power. -/
noncomputable def linearPowerFactorProduct :
    List ((C → F) × ℕ) → MvPolynomial C F
  | [] => 1
  | (a, power) :: rest =>
      ((∑ c : C, a c • MvPolynomial.X c) ^ power) *
        linearPowerFactorProduct rest

/-- Exact field-level convolution over a finite factor list. The split
enumerator is executable even though the symbolic polynomial on the
right side of its specification is not the implementation. -/
def executableLinearPowerProductCoefficient (n : ℕ) :
    List ((C → F) × ℕ) → (C →₀ ℕ) → F
  | [], target => if target = 0 then 1 else 0
  | (a, power) :: rest, target =>
      ∑ split ∈ boundedFinsuppSplits n target,
        directLinearPowerCoefficient a power split.1 *
          executableLinearPowerProductCoefficient n rest split.2

/-- The finite-factor convolution computes exactly the coefficient of
the symbolic product. The coordinate bound is essential: it ensures
the fixed `Fin (n+1)` split grid contains every decomposition. -/
theorem executableLinearPowerProductCoefficient_eq_coeff
    (n : ℕ) (factors : List ((C → F) × ℕ))
    (target : C →₀ ℕ) (hbound : ∀ c, target c ≤ n) :
    executableLinearPowerProductCoefficient (F := F) n factors target =
      (linearPowerFactorProduct (F := F) factors).coeff target := by
  induction factors generalizing target with
  | nil =>
      simp [executableLinearPowerProductCoefficient,
        linearPowerFactorProduct, MvPolynomial.coeff_one, eq_comm]
  | cons factor rest ih =>
      rcases factor with ⟨a, power⟩
      simp only [executableLinearPowerProductCoefficient,
        linearPowerFactorProduct]
      rw [boundedFinsuppSplits_eq_antidiagonal n target hbound,
        MvPolynomial.coeff_mul]
      apply Finset.sum_congr rfl
      intro split hs
      have hright : ∀ c, split.2 c ≤ n := by
        intro c
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hs
        have hc := congrArg (fun s : C →₀ ℕ => s c) hsum
        simp only [Finsupp.add_apply] at hc
        have htarget := hbound c
        omega
      rw [ih split.2 hright,
        coeff_linearForm_pow_eq_direct]

/-- A bounded feature exponent automatically satisfies the coordinate
bound needed by the executable finite-factor program. -/
theorem executableLinearPowerProductCoefficient_bounded_eq_coeff
    (n : ℕ) (factors : List ((C → F) × ℕ))
    (target : BoundedMonomialExponent C n) :
    executableLinearPowerProductCoefficient (F := F) n factors
        (boundedExponentFinsupp C n target) =
      (linearPowerFactorProduct (F := F) factors).coeff
        (boundedExponentFinsupp C n target) := by
  apply executableLinearPowerProductCoefficient_eq_coeff
  intro c
  exact Nat.le_of_lt_succ (target.1 c).isLt

end SymPlGH
