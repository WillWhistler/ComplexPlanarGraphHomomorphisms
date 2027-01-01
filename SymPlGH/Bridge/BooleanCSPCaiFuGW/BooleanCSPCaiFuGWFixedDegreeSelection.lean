module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricBinaryUnaryDressing

/-!
# Selecting degree three or four in the GW binary source

Kowalczyk's thesis, Lemma 70, reduces the degree-prescribed binary
model with equality arities at least three to a hard fixed arity.
For the pair `{3,4}`, this file proves the finite algebraic selection.
The fixed-arity planar hardness theorem itself is a separate source
input, as is its encoded planar reduction.
-/

@[expose] public section

namespace SymPlGH.Bridge

/-- The fixed-arity planar exceptional equations in Kowalczyk's
Lemma 70, for positive `k`.  At `k = 3,4`, the omitted special case
`x = z = 0` is already included by `x^k = z^k`.  This predicate has
no complexity assertion. -/
def GuoWilliamsFixedDegreePlanarEasyEquations
    {K : Type*} [Field K] (k : ℕ) (x y z : K) : Prop :=
  x * z = y ^ 2 ∨
    y = 0 ∨
    (x * z = -(y ^ 2) ∧ x ^ (4 * k) = y ^ (4 * k)) ∨
    x ^ k = z ^ k

private theorem eq_of_pow_three_and_four
    {K : Type*} [Field K] (a b : K)
    (hthree : a ^ 3 = b ^ 3) (hfour : a ^ 4 = b ^ 4) :
    a = b := by
  by_cases hb : b = 0
  · subst b
    have ha : a ^ 3 = 0 := by simpa using hthree
    by_contra hne
    exact (pow_ne_zero 3 hne) ha
  · have hzero : (a - b) * b ^ 3 = 0 := by
      calc
        (a - b) * b ^ 3 = a * b ^ 3 - b ^ 4 := by ring
        _ = a * a ^ 3 - a ^ 4 := by rw [← hthree, ← hfour]
        _ = 0 := by ring
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp hzero).resolve_right (pow_ne_zero 3 hb))

private theorem power_equal_of_antiproduct_and_equal_k
    {K : Type*} [Field K] (x y z : K) (k : ℕ)
    (hanti : x * z = -(y ^ 2))
    (heq : x ^ k = z ^ k) :
    x ^ (4 * k) = y ^ (4 * k) := by
  have htwice : x ^ (2 * k) = z ^ (2 * k) := by
    calc
      x ^ (2 * k) = x ^ (k * 2) := by congr 1; omega
      _ = (x ^ k) ^ 2 := by rw [pow_mul]
      _ = (z ^ k) ^ 2 := by rw [heq]
      _ = z ^ (k * 2) := by rw [pow_mul]
      _ = z ^ (2 * k) := by congr 1; omega
  calc
    x ^ (4 * k) = x ^ ((2 * k) * 2) := by congr 1; omega
    _ = (x ^ (2 * k)) ^ 2 := by rw [pow_mul]
    _ = x ^ (2 * k) * z ^ (2 * k) := by rw [← htwice]; ring
    _ = (x * z) ^ (2 * k) := by rw [mul_pow]
    _ = (-(y ^ 2)) ^ (2 * k) := by rw [hanti]
    _ = ((-(y ^ 2)) ^ 2) ^ k := by rw [pow_mul]
    _ = (y ^ 4) ^ k := by congr 1; ring
    _ = y ^ (4 * k) := by rw [pow_mul]

private theorem fourth_power_ne_of_GW_anti_obstruction
    {K : Type*} [Field K] (x y z : K)
    (hy : y ≠ 0) (hanti : x * z = -(y ^ 2))
    (hneq : x ≠ z) (hnotneg : x ≠ -z) :
    x ^ 4 ≠ y ^ 4 := by
  have hx : x ≠ 0 := by
    intro hx
    have hzero : (0 : K) = -(y ^ 2) := by simpa [hx] using hanti
    have hy2 : y ^ 2 = 0 := neg_eq_zero.mp hzero.symm
    exact (pow_ne_zero 2 hy) hy2
  intro hfour
  have hanti2 : (x * z) ^ 2 = (-(y ^ 2)) ^ 2 :=
    congrArg (fun a : K => a ^ 2) hanti
  have hzero : x ^ 2 * (x ^ 2 - z ^ 2) = 0 := by
    calc
      x ^ 2 * (x ^ 2 - z ^ 2) = x ^ 4 - (x * z) ^ 2 := by ring
      _ = y ^ 4 - (-(y ^ 2)) ^ 2 := by rw [hfour, hanti2]
      _ = 0 := by ring
  have hsq : x ^ 2 = z ^ 2 :=
    sub_eq_zero.mp
      ((mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 2 hx))
  have hfactor : (x - z) * (x + z) = 0 := by
    calc
      (x - z) * (x + z) = x ^ 2 - z ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr hsq
  rcases mul_eq_zero.mp hfactor with hpos | hneg
  · exact hneq (sub_eq_zero.mp hpos)
  · exact hnotneg (eq_neg_of_add_eq_zero_left hneg)

/-- Outside the four GW equations, at least one of the two fixed
equality degrees three and four avoids every fixed-arity planar
exception.  This is only the finite algebraic selection step; it
uses no complexity assertion or model-encoding premise. -/
theorem guoWilliams_outsideEasy_select_degree_three_or_four
    {K : Type*} [Field K] (x y z : K)
    (hnot : ¬ GuoWilliamsBinaryEasyEquations x y z) :
    ¬ GuoWilliamsFixedDegreePlanarEasyEquations 3 x y z ∨
      ¬ GuoWilliamsFixedDegreePlanarEasyEquations 4 x y z := by
  have hprod : x * z ≠ y ^ 2 := by
    intro h
    exact hnot (Or.inl h)
  have hy : y ≠ 0 := by
    intro h
    exact hnot (Or.inr (Or.inl h))
  have hnotAffine : ¬ (x * z = -(y ^ 2) ∧ x = -z) := by
    intro h
    exact hnot (Or.inr (Or.inr (Or.inl h)))
  have hneq : x ≠ z := by
    intro h
    exact hnot (Or.inr (Or.inr (Or.inr h)))
  by_cases hanti : x * z = -(y ^ 2)
  · have hnotneg : x ≠ -z := by
      intro h
      exact hnotAffine ⟨hanti, h⟩
    have hfour := fourth_power_ne_of_GW_anti_obstruction
      x y z hy hanti hneq hnotneg
    have hnotBoth :
        ¬ (x ^ (4 * 3) = y ^ (4 * 3) ∧
            x ^ (4 * 4) = y ^ (4 * 4)) := by
      rintro ⟨hthree, hfour'⟩
      apply hfour
      apply eq_of_pow_three_and_four (x ^ 4) (y ^ 4)
      · simpa only [pow_mul] using hthree
      · simpa only [pow_mul] using hfour'
    by_cases hthree : x ^ (4 * 3) = y ^ (4 * 3)
    · right
      have hfour' : x ^ (4 * 4) ≠ y ^ (4 * 4) := by
        intro h
        exact hnotBoth ⟨hthree, h⟩
      intro heasy
      rcases heasy with h | h | ⟨_, h⟩ | h
      · exact hprod h
      · exact hy h
      · exact hfour' h
      · exact hfour'
          (power_equal_of_antiproduct_and_equal_k x y z 4 hanti h)
    · left
      intro heasy
      rcases heasy with h | h | ⟨_, h⟩ | h
      · exact hprod h
      · exact hy h
      · exact hthree h
      · exact hthree
          (power_equal_of_antiproduct_and_equal_k x y z 3 hanti h)
  · have hnotBoth : ¬ (x ^ 3 = z ^ 3 ∧ x ^ 4 = z ^ 4) := by
      rintro ⟨hthree, hfour⟩
      exact hneq (eq_of_pow_three_and_four x z hthree hfour)
    by_cases hthree : x ^ 3 = z ^ 3
    · right
      have hfour : x ^ 4 ≠ z ^ 4 := by
        intro h
        exact hnotBoth ⟨hthree, h⟩
      intro heasy
      rcases heasy with h | h | ⟨h, _⟩ | h
      · exact hprod h
      · exact hy h
      · exact hanti h
      · exact hfour h
    · left
      intro heasy
      rcases heasy with h | h | ⟨h, _⟩ | h
      · exact hprod h
      · exact hy h
      · exact hanti h
      · exact hthree h

end SymPlGH.Bridge
