module

public import SymPlGH.Algorithm.Pfaffian.FiniteElimination
public import SymPlGH.Statement.RationalHeight

/-!
# Rational Pfaffian output height

The permutation expansion has factorially many summands, but all summands
use the same finite set of matrix entries. A common denominator therefore
gives a much smaller bit bound than repeatedly applying binary addition.
This bounds the exact answer; intermediate elimination values and TM2 time
need separate estimates.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open SymPlGH.Statement
open SymPlGH
open Finset

/-- The binary size of a shared rational denominator is bounded by the
sum of the binary sizes of the input denominators. -/
theorem size_commonDenominator_le (values : Finset ℚ) :
    Nat.size (commonDenominator values) ≤
      1 + ∑ q ∈ values, Nat.size q.den := by
  classical
  unfold commonDenominator
  induction values using Finset.induction with
  | empty => simp
  | @insert q rest hq ih =>
      rw [Finset.prod_insert hq, Finset.sum_insert hq]
      have hmul := natBitEncoding_size_mul_le q.den
        (∏ x ∈ rest, x.den)
      simp only [natBitEncoding_size_eq_natSize] at hmul
      omega

/-- The shared numerator bound used above has binary size linear in the
number of distinct rational factors and their maximum height size. -/
theorem size_commonNumeratorBound_le (values : Finset ℚ) :
    Nat.size (commonNumeratorBound values) ≤
      Nat.size (max 1 (values.sup ratHeight)) + 1 +
        values.card * Nat.size (values.sup ratHeight) := by
  classical
  have hden : ∀ q ∈ values,
      Nat.size q.den ≤ Nat.size (values.sup ratHeight) := by
    intro q hq
    exact Nat.size_le_size
      ((den_le_ratHeight q).trans (Finset.le_sup hq))
  have hsum : (∑ q ∈ values, Nat.size q.den) ≤
      values.card * Nat.size (values.sup ratHeight) := by
    calc
      (∑ q ∈ values, Nat.size q.den) ≤
          ∑ q ∈ values, Nat.size (values.sup ratHeight) := by
            apply Finset.sum_le_sum
            intro q hq
            exact hden q hq
      _ = values.card * Nat.size (values.sup ratHeight) := by simp
  have hmul := natBitEncoding_size_mul_le
    (max 1 (values.sup ratHeight)) (commonDenominator values)
  simp only [natBitEncoding_size_eq_natSize] at hmul
  have hD := size_commonDenominator_le values
  unfold commonNumeratorBound
  omega

/-- The bit size of `n!` is at most `n` times the bit size of `n`, plus one. -/
theorem size_factorial_le (n : ℕ) :
    Nat.size n.factorial ≤ n * Nat.size n + 1 :=
  (Nat.size_le_size (Nat.factorial_le_pow n)).trans
    (natSize_pow_le n n)

end SymPlGH.Algorithm.Pfaffian
