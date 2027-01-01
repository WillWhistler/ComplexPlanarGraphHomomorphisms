module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuIncompatibleGeometryDeletion

/-!
# Selecting a noncancelling unary from three weights

The singleton-factor branches of Cai–Fu Theorem 3.5 attach one of
three distinct available unaries. A nonzero local unary factor
rules out at most one weight, so one common choice avoids
cancellation for two such factors.
-/

@[expose] public section

namespace SymPlGH.Bridge

/-- Scalar obtained by contracting a unary Boolean factor against
the normalized unary of the given weight. -/
def caiFuUnaryWeightValue
    {K : Type} [Field K]
    (unary : Fin 2 → K) (weight : K) : K :=
  unary 0 + weight * unary 1

/-- A nonzero unary factor has at most one cancelling normalized
unary weight. -/
theorem caiFuUnaryWeightValue_root_unique
    {K : Type} [Field K]
    (unary : Fin 2 → K)
    (hnonzero : ∃ bit, unary bit ≠ 0)
    (first second : K)
    (hfirst : caiFuUnaryWeightValue unary first = 0)
    (hsecond : caiFuUnaryWeightValue unary second = 0) :
    first = second := by
  by_cases hone : unary 1 = 0
  · have hzero : unary 0 ≠ 0 := by
      obtain ⟨bit, hbit⟩ := hnonzero
      fin_cases bit
      · simpa using hbit
      · exact False.elim (hbit hone)
    exact False.elim (hzero (by
      simpa [caiFuUnaryWeightValue, hone]
        using hfirst))
  · have hmul : (first - second) * unary 1 = 0 := by
      calc
        (first - second) * unary 1 =
            caiFuUnaryWeightValue unary first -
              caiFuUnaryWeightValue unary second := by
                unfold caiFuUnaryWeightValue
                ring
        _ = 0 := by rw [hfirst, hsecond]; ring
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp hmul).resolve_right hone)

/-- Three distinct candidate weights contain one that preserves
both nonzero unary factors. -/
theorem caiFuUnaryWeightValue_choose_three_for_two
    {K : Type} [Field K]
    (firstUnary secondUnary : Fin 2 → K)
    (hfirstNonzero : ∃ bit, firstUnary bit ≠ 0)
    (hsecondNonzero : ∃ bit, secondUnary bit ≠ 0)
    (first second third : K)
    (hfirstSecond : first ≠ second)
    (hfirstThird : first ≠ third)
    (hsecondThird : second ≠ third) :
    ∃ weight : K,
      (weight = first ∨ weight = second ∨
        weight = third) ∧
      caiFuUnaryWeightValue firstUnary weight ≠ 0 ∧
      caiFuUnaryWeightValue secondUnary weight ≠ 0 := by
  by_cases hfirstRoot :
      caiFuUnaryWeightValue firstUnary first = 0
  · have hfirstSecondValue :
        caiFuUnaryWeightValue firstUnary second ≠ 0 := by
      intro hroot
      exact hfirstSecond
        (caiFuUnaryWeightValue_root_unique
          firstUnary hfirstNonzero first second
          hfirstRoot hroot)
    by_cases hsecondRoot :
        caiFuUnaryWeightValue secondUnary second = 0
    · have hfirstThirdValue :
          caiFuUnaryWeightValue firstUnary third ≠ 0 := by
        intro hroot
        exact hfirstThird
          (caiFuUnaryWeightValue_root_unique
            firstUnary hfirstNonzero first third
            hfirstRoot hroot)
      have hsecondThirdValue :
          caiFuUnaryWeightValue secondUnary third ≠ 0 := by
        intro hroot
        exact hsecondThird
          (caiFuUnaryWeightValue_root_unique
            secondUnary hsecondNonzero second third
            hsecondRoot hroot)
      exact ⟨third, Or.inr (Or.inr rfl),
        hfirstThirdValue, hsecondThirdValue⟩
    · exact ⟨second, Or.inr (Or.inl rfl),
        hfirstSecondValue, hsecondRoot⟩
  · by_cases hsecondFirstRoot :
        caiFuUnaryWeightValue secondUnary first = 0
    · have hsecondSecondValue :
          caiFuUnaryWeightValue secondUnary second ≠ 0 := by
        intro hroot
        exact hfirstSecond
          (caiFuUnaryWeightValue_root_unique
            secondUnary hsecondNonzero first second
            hsecondFirstRoot hroot)
      by_cases hfirstSecondRoot :
          caiFuUnaryWeightValue firstUnary second = 0
      · have hfirstThirdValue :
            caiFuUnaryWeightValue firstUnary third ≠ 0 := by
          intro hroot
          exact hsecondThird
            (caiFuUnaryWeightValue_root_unique
              firstUnary hfirstNonzero second third
              hfirstSecondRoot hroot)
        have hsecondThirdValue :
            caiFuUnaryWeightValue secondUnary third ≠ 0 := by
          intro hroot
          exact hfirstThird
            (caiFuUnaryWeightValue_root_unique
              secondUnary hsecondNonzero first third
              hsecondFirstRoot hroot)
        exact ⟨third, Or.inr (Or.inr rfl),
          hfirstThirdValue, hsecondThirdValue⟩
      · exact ⟨second, Or.inr (Or.inl rfl),
          hfirstSecondRoot, hsecondSecondValue⟩
    · exact ⟨first, Or.inl rfl,
        hfirstRoot, hsecondFirstRoot⟩

end SymPlGH.Bridge
