module

public import SymPlGH.Core.Finite.FinitePrimeCharacter
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.List.Indexes

/-!
# Separation of finite prime-coordinate products

The rational `p`-adic valuation recovers the exponent of each distinct
prime in a finite product of integer prime powers. Consequently the
prime character, even after embedding into complex units, is injective.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped BigOperators

variable (J : Type*) [Fintype J]

/-- The prime attached to an index, as a rational unit. -/
noncomputable def rationalPrimeUnit (j : J) : ℚˣ :=
  Units.mk0 (primeForFiniteIndex J j : ℚ) (by
    exact_mod_cast (primeForFiniteIndex_prime J j).ne_zero)

/-- The homomorphism sending an integer vector to the product of the attached primes to those
    exponents. -/
noncomputable def finiteRationalPrimeCharacter :
    (J → Multiplicative ℤ) →* ℚˣ where
  toFun vector := ∏ j : J,
    (rationalPrimeUnit J j) ^ (Multiplicative.toAdd (vector j))
  map_one' := by simp
  map_mul' first second := by
    change (∏ j : J,
      (rationalPrimeUnit J j) ^
        (Multiplicative.toAdd (first j) +
          Multiplicative.toAdd (second j))) = _
    simp only [zpow_add, Finset.prod_mul_distrib]

omit [Fintype J] in
/-- Valuation of a finite product of rational units. -/
private theorem padicValRat_units_prod
    (p : ℕ) [Fact (Nat.Prime p)]
    (s : Finset J) (f : J → ℚˣ) :
    padicValRat p ((∏ j ∈ s, f j : ℚˣ) : ℚ) =
      ∑ j ∈ s, padicValRat p (f j : ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.prod_insert ha, Finset.sum_insert ha,
        Units.val_mul]
      rw [padicValRat.mul (Units.ne_zero _) (Units.ne_zero _), ih]

/-- The `j`-th valuation reads off exactly the `j`-th integer
coordinate. -/
theorem finiteRationalPrimeCharacter_valuation
    (vector : J → Multiplicative ℤ) (j : J) :
    padicValRat (primeForFiniteIndex J j)
      ((finiteRationalPrimeCharacter J vector : ℚˣ) : ℚ) =
        Multiplicative.toAdd (vector j) := by
  classical
  letI : Fact (Nat.Prime (primeForFiniteIndex J j)) :=
    ⟨primeForFiniteIndex_prime J j⟩
  change padicValRat (primeForFiniteIndex J j)
      ((∏ k : J,
        (rationalPrimeUnit J k) ^
          Multiplicative.toAdd (vector k) : ℚˣ) : ℚ) = _
  rw [padicValRat_units_prod]
  simp only [Units.val_zpow_eq_zpow_val, padicValRat.zpow]
  have hprime (k : J) :
      padicValRat (primeForFiniteIndex J j)
        (rationalPrimeUnit J k : ℚ) =
          if j = k then 1 else 0 := by
    rw [show (rationalPrimeUnit J k : ℚ) =
      (primeForFiniteIndex J k : ℚ) from Units.val_mk0 _]
    rw [padicValRat.of_nat]
    split_ifs with h
    · subst k
      exact_mod_cast
        (Nat.Prime.multiplicity_self (p := primeForFiniteIndex J j))
    · letI : Fact (Nat.Prime (primeForFiniteIndex J k)) :=
        ⟨primeForFiniteIndex_prime J k⟩
      exact_mod_cast
        (multiplicity_primes
          ((primeForFiniteIndex_injective J).ne h))
  simp_rw [hprime]
  simp

/-- Rational prime coordinates are uniquely recoverable. -/
theorem finiteRationalPrimeCharacter_injective :
    Function.Injective (finiteRationalPrimeCharacter J) := by
  intro first second heq
  funext j
  apply Multiplicative.toAdd.injective
  have hval := congrArg
    (fun unit : ℚˣ => padicValRat (primeForFiniteIndex J j) (unit : ℚ))
      heq
  simpa only [finiteRationalPrimeCharacter_valuation] using hval

/-- The canonical embedding of rational units into complex units. -/
noncomputable def rationalUnitsToComplex : ℚˣ →* ℂˣ :=
  Units.map (Rat.castHom ℂ).toMonoidHom

/-- The rational prime unit maps to the complex prime unit. -/
theorem rationalPrimeUnit_toComplex (j : J) :
    rationalUnitsToComplex (rationalPrimeUnit J j) =
      primeUnit J j := by
  apply Units.val_injective
  simp [rationalUnitsToComplex, rationalPrimeUnit, primeUnit]

/-- The finite prime character is the complex image of the rational prime character. -/
theorem finitePrimeCharacter_eq_rationalMap
    (vector : J → Multiplicative ℤ) :
    finitePrimeCharacter J vector =
      rationalUnitsToComplex (finiteRationalPrimeCharacter J vector) := by
  simp only [finitePrimeCharacter, finiteRationalPrimeCharacter,
    MonoidHom.coe_mk, OneHom.coe_mk]
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [map_zpow, rationalPrimeUnit_toComplex]

/-- Every rational prime-coordinate product is strictly positive,
including negative integer exponents. -/
theorem finiteRationalPrimeCharacter_pos
    (vector : J → Multiplicative ℤ) :
    0 < ((finiteRationalPrimeCharacter J vector : ℚˣ) : ℚ) := by
  change 0 < ((∏ j : J,
    (rationalPrimeUnit J j) ^
      Multiplicative.toAdd (vector j) : ℚˣ) : ℚ)
  rw [Units.coe_prod]
  apply Finset.prod_pos
  intro j _
  rw [Units.val_zpow_eq_zpow_val]
  change 0 < (primeForFiniteIndex J j : ℚ) ^
    Multiplicative.toAdd (vector j)
  apply zpow_pos
  exact_mod_cast (primeForFiniteIndex_prime J j).pos

/-- The complex magnitude is precisely the positive rational prime
product, viewed as a real number. -/
theorem finitePrimeCharacter_norm
    (vector : J → Multiplicative ℤ) :
    ‖((finitePrimeCharacter J vector : ℂˣ) : ℂ)‖ =
      (((finiteRationalPrimeCharacter J vector : ℚˣ) : ℚ) : ℝ) := by
  rw [finitePrimeCharacter_eq_rationalMap]
  have hcast :
      ((rationalUnitsToComplex
        (finiteRationalPrimeCharacter J vector) : ℂˣ) : ℂ) =
        ((((finiteRationalPrimeCharacter J vector : ℚˣ) : ℚ) : ℂ)) := by
    simp [rationalUnitsToComplex]
  rw [hcast, Complex.norm_ratCast]
  exact abs_of_pos (Rat.cast_pos.mpr
    (finiteRationalPrimeCharacter_pos J vector))

/-- The magnitude alone separates finite prime-coordinate vectors. -/
theorem finitePrimeCharacter_norm_injective :
    Function.Injective
      (fun vector : J → Multiplicative ℤ =>
        ‖((finitePrimeCharacter J vector : ℂˣ) : ℂ)‖) := by
  intro first second heq
  change ‖((finitePrimeCharacter J first : ℂˣ) : ℂ)‖ =
    ‖((finitePrimeCharacter J second : ℂˣ) : ℂ)‖ at heq
  rw [finitePrimeCharacter_norm J first,
    finitePrimeCharacter_norm J second] at heq
  have hrat := (Rat.cast_injective (α := ℝ)) heq
  apply finiteRationalPrimeCharacter_injective J
  exact Units.val_injective hrat

end SymPlGH.Core
