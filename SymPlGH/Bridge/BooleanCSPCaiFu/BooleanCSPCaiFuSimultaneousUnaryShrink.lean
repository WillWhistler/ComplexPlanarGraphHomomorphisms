module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuProductTypePortPermutation

/-!
# Cai–Fu Theorem 3.5: simultaneous unary shrink coefficients

After contracting all but one variable in each common-partition
factor, Cai–Fu chooses one of three distinct `[1,t]` unaries to keep
*both* surviving factor values nonzero. This module proves that
choice and its finite-product form. It supplies the nonzero scalar
premises of the rank-two obstruction without assuming the scalars.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- Contract a two-entry table by the unary `[1,weight]`. -/
def caiFuUnaryValue
    {K : Type} [Field K]
    (vector : Fin 2 → K) (weight : K) : K :=
  vector 0 + weight * vector 1

/-- A nonzero unary vector can vanish under at most one normalized
unary contraction. -/
theorem caiFuUnaryValue_nonzero_of_other_zero
    {K : Type} [Field K]
    (vector : Fin 2 → K)
    (first second : K) (hweights : first ≠ second)
    (hvector : vector 0 ≠ 0 ∨ vector 1 ≠ 0)
    (hfirst : caiFuUnaryValue vector first = 0) :
    caiFuUnaryValue vector second ≠ 0 := by
  intro hsecond
  have hsecondEntry : vector 1 = 0 := by
    have hdiff :
        (second - first) * vector 1 = 0 := by
      unfold caiFuUnaryValue at hfirst hsecond
      linear_combination hsecond - hfirst
    exact (mul_eq_zero.mp hdiff).resolve_left
      (sub_ne_zero.mpr hweights.symm)
  have hfirstEntry : vector 0 = 0 := by
    simpa [caiFuUnaryValue, hsecondEntry] using hfirst
  rcases hvector with hzero | hzero
  · exact hzero hfirstEntry
  · exact hzero hsecondEntry

/-- Three pairwise distinct normalized unaries contain one which
does not annihilate either of two nonzero unary factors. This is
exactly the choice used in the common-partition proof of Cai–Fu
Theorem 3.5, Step 2. -/
theorem caiFuThreeWeights_avoidTwoZeros
    {K : Type} [Field K]
    (first second : Fin 2 → K)
    (a b c : K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hfirst : first 0 ≠ 0 ∨ first 1 ≠ 0)
    (hsecond : second 0 ≠ 0 ∨ second 1 ≠ 0) :
    ∃ weight : K,
      (weight = a ∨ weight = b ∨ weight = c) ∧
      caiFuUnaryValue first weight ≠ 0 ∧
      caiFuUnaryValue second weight ≠ 0 := by
  by_cases hfa : caiFuUnaryValue first a = 0
  · have hfb := caiFuUnaryValue_nonzero_of_other_zero
      first a b hab hfirst hfa
    have hfc := caiFuUnaryValue_nonzero_of_other_zero
      first a c hac hfirst hfa
    by_cases hsb : caiFuUnaryValue second b = 0
    · have hsc := caiFuUnaryValue_nonzero_of_other_zero
        second b c hbc hsecond hsb
      exact ⟨c, Or.inr (Or.inr rfl), hfc, hsc⟩
    · exact ⟨b, Or.inr (Or.inl rfl), hfb, hsb⟩
  · by_cases hsa : caiFuUnaryValue second a = 0
    · have hsb := caiFuUnaryValue_nonzero_of_other_zero
        second a b hab hsecond hsa
      have hsc := caiFuUnaryValue_nonzero_of_other_zero
        second a c hac hsecond hsa
      by_cases hfb : caiFuUnaryValue first b = 0
      · have hfc := caiFuUnaryValue_nonzero_of_other_zero
          first b c hbc hfirst hfb
        exact ⟨c, Or.inr (Or.inr rfl), hfc, hsc⟩
      · exact ⟨b, Or.inr (Or.inl rfl), hfb, hsb⟩
    · exact ⟨a, Or.inl rfl, hfa, hsa⟩

/-- For a finite family of pairs of nonzero unary factors, make
the three-way choice separately for every factor. Both resulting
scalar products are nonzero, exactly as needed before the rank-two
matrix argument. -/
theorem caiFuFiniteBlocks_simultaneousUnaryShrink
    {K Index : Type} [Field K]
    (blocks : Finset Index)
    (first second : Index → Fin 2 → K)
    (a b c : K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hfirst : ∀ index, first index 0 ≠ 0 ∨ first index 1 ≠ 0)
    (hsecond : ∀ index, second index 0 ≠ 0 ∨ second index 1 ≠ 0) :
    ∃ choice : Index → K,
      (∀ index ∈ blocks,
        choice index = a ∨ choice index = b ∨ choice index = c) ∧
      (∏ index ∈ blocks,
        caiFuUnaryValue (first index) (choice index)) ≠ 0 ∧
      (∏ index ∈ blocks,
        caiFuUnaryValue (second index) (choice index)) ≠ 0 := by
  have hexists : ∀ index : Index, ∃ weight : K,
      (weight = a ∨ weight = b ∨ weight = c) ∧
      caiFuUnaryValue (first index) weight ≠ 0 ∧
      caiFuUnaryValue (second index) weight ≠ 0 := by
    intro index
    exact caiFuThreeWeights_avoidTwoZeros
      (first index) (second index) a b c
      hab hac hbc (hfirst index) (hsecond index)
  choose choice hchoice using hexists
  refine ⟨choice, ?_, ?_, ?_⟩
  · intro index hmem
    exact (hchoice index).1
  · exact Finset.prod_ne_zero_iff.mpr
      (fun index hmem => (hchoice index).2.1)
  · exact Finset.prod_ne_zero_iff.mpr
      (fun index hmem => (hchoice index).2.2)

end SymPlGH.Bridge
