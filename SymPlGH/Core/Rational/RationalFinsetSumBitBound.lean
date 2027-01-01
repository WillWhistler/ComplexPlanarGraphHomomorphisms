module

public import SymPlGH.Complexity.Structured.RationalListSum

/-!
# Bit length of a finite exact rational sum

The height bound for one rational addition extends to arbitrary
finite sums with linear dependence on the total source coefficient
bits and the number of summands. This estimate is used for the
phase-I row magnifier.
-/

@[expose] public section

namespace SymPlGH.Core

open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open scoped Classical BigOperators

private theorem rationalFinsetSum_heightSize_le
    {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    Nat.size (ratHeight (∑ i ∈ s, f i)) ≤
      Nat.size (ratHeight (0 : ℚ)) +
        ∑ i ∈ s, (ratBitEncoding.size (f i) + 2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have hstep := rationalAdd_heightSize_le
        (f i) (∑ j ∈ s, f j)
      have hentry := heightSize_le_rationalSize (f i)
      rw [Finset.sum_insert hi]
      omega

/-- A finite rational sum has an explicit source-bit bound. -/
theorem ratBitEncoding_size_finset_sum_le
    {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    ratBitEncoding.size (∑ i ∈ s, f i) ≤
      3 * ((∑ i ∈ s, ratBitEncoding.size (f i)) +
        2 * s.card + 1) + 3 := by
  classical
  have hheight := rationalFinsetSum_heightSize_le s f
  have hresult :=
    rationalSize_le_heightSize (∑ i ∈ s, f i)
  have hzero :
      Nat.size (ratHeight (0 : ℚ)) = 1 := by decide
  have hsum :
      (∑ i ∈ s, (ratBitEncoding.size (f i) + 2)) =
        (∑ i ∈ s, ratBitEncoding.size (f i)) +
          2 * s.card := by
    rw [Finset.sum_add_distrib]
    simp
    omega
  omega

/-- The bit length of a rational absolute value is linearly bounded
by that of the original rational. -/
theorem ratBitEncoding_size_abs_le
    (q : ℚ) :
    ratBitEncoding.size |q| ≤
      3 * ratBitEncoding.size q + 3 := by
  have hresult := rationalSize_le_heightSize |q|
  have hheight := heightSize_le_rationalSize q
  have habs : ratHeight |q| = ratHeight q := by
    rcases le_total q 0 with h | h
    · rw [abs_of_nonpos h, ratHeight_neg]
    · rw [abs_of_nonneg h]
  rw [habs] at hresult
  omega

/-- One rational addition has a linear encoded-size bound. -/
theorem ratBitEncoding_size_add_le
    (left right : ℚ) :
    ratBitEncoding.size (left + right) ≤
      3 * (ratBitEncoding.size left +
        ratBitEncoding.size right + 2) + 3 := by
  have hresult := rationalSize_le_heightSize (left + right)
  have hstep := rationalAdd_heightSize_le left right
  have hleft := heightSize_le_rationalSize left
  have hright := heightSize_le_rationalSize right
  omega

/-- Negating a rational has a linear encoded-size bound. -/
theorem ratBitEncoding_size_neg_le
    (q : ℚ) :
    ratBitEncoding.size (-q) ≤
      3 * ratBitEncoding.size q + 3 := by
  have hresult := rationalSize_le_heightSize (-q)
  have hheight := heightSize_le_rationalSize q
  rw [ratHeight_neg] at hresult
  omega

end SymPlGH.Core
