module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import SymPlGH.Encoding.Basic
public import SymPlGH.Encoding.Integer
public import SymPlGH.Encoding.Rational
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Action.FunLike
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Data.Int.CharZero
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.ToFun

/-!
# Exact denominator clearing for a finite rational equality row

A single positive common denominator converts every rational
coefficient and right-hand side into integer coefficients. The
resulting equality has exactly the same rational solutions.
-/

@[expose] public section

namespace SymPlGH.Core

open SymPlGH
open scoped Classical

variable {ι : Type*}
/-- A positive denominator shared by one rational equality row. -/
def rationalRowDenominator
    (s : Finset ι) (coeff : ι → ℚ) (rhs : ℚ) : ℕ :=
  rhs.den * ∏ i ∈ s, (coeff i).den

/-- The row denominator is positive. -/
theorem rationalRowDenominator_pos
    (s : Finset ι) (coeff : ι → ℚ) (rhs : ℚ) :
    0 < rationalRowDenominator s coeff rhs := by
  unfold rationalRowDenominator
  apply Nat.mul_pos rhs.den_pos
  exact Finset.prod_pos fun i hi => (coeff i).den_pos


/-- The binary length of a finite product is bounded by the sum of
the factor lengths, with one bit for the empty product. -/
theorem natBitEncoding_size_finset_prod_le
    (s : Finset ι) (f : ι → ℕ) :
    natBitEncoding.size (∏ i ∈ s, f i) ≤
      1 + ∑ i ∈ s, natBitEncoding.size (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty, add_zero]
      decide
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      calc
        natBitEncoding.size (f i * ∏ j ∈ s, f j) ≤
            natBitEncoding.size (f i) +
              natBitEncoding.size (∏ j ∈ s, f j) :=
          natBitEncoding_size_mul_le _ _
        _ ≤ natBitEncoding.size (f i) +
            (1 + ∑ j ∈ s, natBitEncoding.size (f j)) :=
          Nat.add_le_add_left ih _
        _ = 1 +
            (natBitEncoding.size (f i) +
              ∑ j ∈ s, natBitEncoding.size (f j)) := by omega
/-- A direct input-bit bound for the common denominator. -/
theorem rationalRowDenominator_bitSize_le
    (s : Finset ι) (coeff : ι → ℚ) (rhs : ℚ) :
    natBitEncoding.size (rationalRowDenominator s coeff rhs) ≤
      natBitEncoding.size rhs.den + 1 +
        ∑ i ∈ s, natBitEncoding.size (coeff i).den := by
  unfold rationalRowDenominator
  calc
    natBitEncoding.size
        (rhs.den * ∏ i ∈ s, (coeff i).den) ≤
        natBitEncoding.size rhs.den +
          natBitEncoding.size
            (∏ i ∈ s, (coeff i).den) :=
      natBitEncoding_size_mul_le _ _
    _ ≤ natBitEncoding.size rhs.den +
        (1 + ∑ i ∈ s,
          natBitEncoding.size (coeff i).den) :=
      Nat.add_le_add_left
        (natBitEncoding_size_finset_prod_le s
          (fun i => (coeff i).den)) _
    _ = _ := by omega

/-- The common denominator length is bounded directly by the
canonical rational input lengths of its row. -/
theorem rationalRowDenominator_bitSize_le_input
    (s : Finset ι) (coeff : ι → ℚ) (rhs : ℚ) :
    natBitEncoding.size (rationalRowDenominator s coeff rhs) ≤
      ratBitEncoding.size rhs + 1 +
        ∑ i ∈ s, ratBitEncoding.size (coeff i) := by
  have hD := rationalRowDenominator_bitSize_le s coeff rhs
  have hrhs : natBitEncoding.size rhs.den ≤
      ratBitEncoding.size rhs := by
    rw [ratBitEncoding_size]
    omega
  have hcoeff :
      (∑ i ∈ s, natBitEncoding.size (coeff i).den) ≤
        ∑ i ∈ s, ratBitEncoding.size (coeff i) := by
    apply Finset.sum_le_sum
    intro i hi
    rw [ratBitEncoding_size]
    omega
  omega

/-- The denominator of the right-hand side divides the row denominator. -/
theorem rationalRowDenominator_dvd_rhs
    (s : Finset ι) (coeff : ι → ℚ) (rhs : ℚ) :
    rhs.den ∣ rationalRowDenominator s coeff rhs := by
  unfold rationalRowDenominator
  exact dvd_mul_right _ _

/-- The denominator of each coefficient divides the row denominator. -/
theorem rationalRowDenominator_dvd_coeff
    (s : Finset ι) (coeff : ι → ℚ) (rhs : ℚ)
    (i : ι) (hi : i ∈ s) :
    (coeff i).den ∣ rationalRowDenominator s coeff rhs := by
  unfold rationalRowDenominator
  exact (Finset.dvd_prod_of_mem (fun j => (coeff j).den) hi).trans
    (dvd_mul_left _ _)


/-- Clearing one coefficient with a supplied denominator divisible
by its reduced denominator produces an integer with the exact
expected rational value. -/
def rationalClearedCoefficient
    (D : ℕ) (q : ℚ) : ℤ :=
  ((D / q.den : ℕ) : ℤ) * q.num

/-- If the denominator of `q` divides `D`, the cleared coefficient is `D q`. -/
theorem rationalClearedCoefficient_cast
    (D : ℕ) (q : ℚ) (hdiv : q.den ∣ D) :
    (rationalClearedCoefficient D q : ℚ) = (D : ℚ) * q := by
  unfold rationalClearedCoefficient
  rw [Int.cast_mul, Int.cast_natCast,
    Rat.natCast_div D q.den hdiv]
  calc
    (D : ℚ) / (q.den : ℚ) * (q.num : ℚ) =
        (D : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by ring
    _ = (D : ℚ) * q := by rw [q.num_div_den]

/-- Signed binary encoding is bounded by the binary size of the
absolute value, plus its sign bit. -/
theorem intBitEncoding_size_le_natAbs_add_one (z : ℤ) :
    intBitEncoding.size z ≤
      natBitEncoding.size z.natAbs + 1 := by
  cases z with
  | ofNat n =>
      rfl
  | negSucc n =>
      have h := natBitEncoding_size_mono (Nat.le_succ n)
      simpa only [intBitEncoding_size_negSucc,
        Int.natAbs_negSucc, natBitEncoding_size]
        using Nat.add_le_add_right h 1

/-- The bit size of the absolute value of an integer is at most its integer bit size. -/
theorem natAbs_size_le_intBitEncoding (z : ℤ) :
    natBitEncoding.size z.natAbs ≤ intBitEncoding.size z := by
  cases z with
  | ofNat n =>
      change (Computability.encodeNat n).length ≤
        (Computability.encodeNat n).length + 1
      omega
  | negSucc n =>
      have h := natBitEncoding_size_succ_le n
      simpa only [intBitEncoding_size_negSucc,
        Int.natAbs_negSucc, natBitEncoding_size]
        using h

/-- Clearing one rational coefficient adds at most the common
denominator's binary length to the numerator length, plus the sign
bit. -/
theorem rationalClearedCoefficient_bitSize_le
    (D : ℕ) (q : ℚ) :
    intBitEncoding.size (rationalClearedCoefficient D q) ≤
      natBitEncoding.size D +
        natBitEncoding.size q.num.natAbs + 1 := by
  have habs := intBitEncoding_size_le_natAbs_add_one
    (rationalClearedCoefficient D q)
  have hmul := natBitEncoding_size_mul_le
    (D / q.den) q.num.natAbs
  have hdiv := natBitEncoding_size_mono
    (Nat.div_le_self D q.den)
  unfold rationalClearedCoefficient at habs ⊢
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs
  omega

/-- The cleared coefficient is linearly bounded by the common
denominator and the canonical input rational code. -/
theorem rationalClearedCoefficient_bitSize_le_input
    (D : ℕ) (q : ℚ) :
    intBitEncoding.size (rationalClearedCoefficient D q) ≤
      natBitEncoding.size D + ratBitEncoding.size q + 1 := by
  have h := rationalClearedCoefficient_bitSize_le D q
  have hnum := natAbs_size_le_intBitEncoding q.num
  rw [ratBitEncoding_size]
  omega

variable {κ : Type*} [Fintype ι]
/-- The integer coefficient matrix obtained by clearing each row
against its own right-hand side. -/
def rationalMatrixClearedCoefficients
    (A : Matrix κ ι ℚ) (b : κ → ℚ) : Matrix κ ι ℤ :=
  fun r i =>
    rationalClearedCoefficient
      (rationalRowDenominator Finset.univ (A r) (b r))
      (A r i)

/-- The matching integer right-hand side. -/
def rationalMatrixClearedRHS
    (A : Matrix κ ι ℚ) (b : κ → ℚ) : κ → ℤ :=
  fun r =>
    rationalClearedCoefficient
      (rationalRowDenominator Finset.univ (A r) (b r))
      (b r)


end SymPlGH.Core
