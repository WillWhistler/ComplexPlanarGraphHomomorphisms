module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuUniformPhaseGram

@[expose] public section

attribute [local simp] Function.swap

/-!
# Strict Gram moments on two and three Boolean ports

Two relative fourth roots with different squares give moment two.
Four relative fourth roots with a common square and a sign defect
give moment four. Their full diagonal moments are four and sixteen.
-/

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem
open scoped BigOperators

private theorem twoFourthRoots_moment {K : Type} [Field K] (a b : K)
    (aRoot : a ^ 4 = 1) (bRoot : b ^ 4 = 1) (different : a ^ 2 ≠ b ^ 2) :
    (a + b) * (a ^ 3 + b ^ 3) = 2 := by
  have product : (a ^ 2 - b ^ 2) * (a ^ 2 + b ^ 2) = 0 := by
    linear_combination aRoot - bRoot
  have opposite : a ^ 2 + b ^ 2 = 0 := (mul_eq_zero.mp product).resolve_left (sub_ne_zero.mpr different)
  linear_combination aRoot + bRoot + (a * b) * opposite

private theorem fourFourthRoots_moment {K : Type} [Field K] (a b c d : K)
    (aRoot : a ^ 4 = 1) (bSquare : b ^ 2 = a ^ 2) (cSquare : c ^ 2 = a ^ 2)
    (dSquare : d ^ 2 = a ^ 2) (different : d * a ≠ b * c) :
    (a + b + c + d) * (a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3) = 4 := by
  have signs (value : K) (square : value ^ 2 = a ^ 2) : value = a ∨ value = -a := by
    have product : (value - a) * (value + a) = 0 := by linear_combination square
    exact (mul_eq_zero.mp product).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  rcases signs b bSquare with sameB | negB <;> rcases signs c cSquare with sameC | negC <;>
    rcases signs d dSquare with sameD | negD <;> subst b <;> subst c <;> subst d <;>
    try simp only [neg_mul, mul_neg, neg_neg] at different
  all_goals first | contradiction | linear_combination 4 * aRoot

private theorem sumUnary {K : Type} [AddCommMonoid K] (f : (Fin 1 → Fin 2) → K) :
    (∑ tail : Fin 1 → Fin 2, f tail) = f ![0] + f ![1] := by
  let e := Equiv.funUnique (Fin 1) (Fin 2)
  calc
    _ = ∑ x : Fin 2, f (e.symm x) := by
      apply Fintype.sum_equiv e
      intro word
      simp
    _ = _ := by
      rw [Fin.sum_univ_two]
      have const (bit : Fin 2) : e.symm bit = ![bit] := by
        funext i
        fin_cases i
        rfl
      rw [const, const]

private theorem sum_binary {K : Type} [AddCommMonoid K] (f : (Fin 2 → Fin 2) → K) :
    (∑ tail : Fin 2 → Fin 2, f tail) = f ![0,0] + f ![0,1] + f ![1,0] + f ![1,1] := by
  let e := finTwoArrowEquiv (Fin 2)
  calc
    _ = ∑ pair : Fin 2 × Fin 2, f (e.symm pair) := by
      apply Fintype.sum_equiv e
      intro word
      simp
    _ = _ := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
      change f ![0,0] + f ![0,1] + (f ![1,0] + f ![1,1]) = _
      simp only [add_assoc]

/-- A binary fourth-root table with an odd mixed phase coefficient
gives a positive hard binary by its transpose Gram product. -/
theorem CaiFuUniformPhaseTable.structuredHard_of_binarySquareDefect
    {P : Presentation 2} {L : WeightedLanguage P.K 2} (source : CaiFuUniformPhaseTable P L 2)
    (different : source.relativeRatio ![0] ^ 2 ≠ source.relativeRatio ![1] ^ 2) :
    CheckedRawCSPStructuredTuringHard P L := by
  apply source.structuredHard_of_gramMoment 2 (by decide) (by decide)
  rw [sumUnary, sumUnary]
  exact twoFourthRoots_moment _ _ (source.relativeRatio_fourth _) (source.relativeRatio_fourth _) different

/-- If all two-port faces have even mixed phase, a nonzero cubic
coefficient gives a sign defect and a positive hard binary. -/
theorem CaiFuUniformPhaseTable.structuredHard_of_ternarySignDefect
    {P : Presentation 2} {L : WeightedLanguage P.K 2} (source : CaiFuUniformPhaseTable P L 3)
    (bSquare : source.relativeRatio ![0,1] ^ 2 = source.relativeRatio ![0,0] ^ 2)
    (cSquare : source.relativeRatio ![1,0] ^ 2 = source.relativeRatio ![0,0] ^ 2)
    (dSquare : source.relativeRatio ![1,1] ^ 2 = source.relativeRatio ![0,0] ^ 2)
    (different : source.relativeRatio ![1,1] * source.relativeRatio ![0,0] ≠
      source.relativeRatio ![0,1] * source.relativeRatio ![1,0]) :
    CheckedRawCSPStructuredTuringHard P L := by
  apply source.structuredHard_of_gramMoment 4 (by decide) (by decide)
  rw [sum_binary, sum_binary]
  exact fourFourthRoots_moment _ _ _ _ (source.relativeRatio_fourth _) bSquare cSquare dSquare different

end SymPlGH.Bridge
