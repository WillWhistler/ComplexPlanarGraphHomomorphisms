module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualFreePinCap
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAffineSectionRootRatios

/-!
# The support-overlap contraction in Cai–Fu Lemma 3.8

One projected word has both fibres live and another has only one.
If the incoming nonzero entries have a common fourth power, the
weighted cap either cancels at the double fibre or has unequal
nonzero fourth powers and is outside the affine class.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Core.CaiFu
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.GHStatement (IsCFGWBinaryAffine)

/-- The sum of two entries with a common nonzero fourth power has
a different fourth power, whether or not the entries cancel. -/
theorem caiFuSameFourthPower_add_fourth_ne
    {K : Type} [Field K] [CharZero K] (a b : K)
    (live : a ≠ 0) (same : b ^ 4 = a ^ 4) :
    (a + b) ^ 4 ≠ a ^ 4 := by
  have nonzero := pow_ne_zero 4 live
  have factors : (b ^ 2 - a ^ 2) * (b ^ 2 + a ^ 2) = 0 := by
    calc
      _ = b ^ 4 - a ^ 4 := by ring
      _ = 0 := sub_eq_zero.mpr same
  rcases mul_eq_zero.mp factors with equal | negative
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp equal) with sameValue | cancel
    · subst b
      intro eq
      apply (show (16 : K) ≠ 1 by norm_num)
      apply mul_right_cancel₀ nonzero
      calc
        _ = (a + a) ^ 4 := by ring
        _ = a ^ 4 := eq
        _ = _ := (one_mul _).symm
    · subst b
      simpa using Ne.symm nonzero
  · have square : b ^ 2 = -(a ^ 2) := add_eq_zero_iff_eq_neg.mp negative
    have sumSquare : (a + b) ^ 2 = 2 * a * b := by linear_combination square
    have sumFourth : (a + b) ^ 4 = (-4 : K) * a ^ 4 := by
      calc
        _ = ((a + b) ^ 2) ^ 2 := by ring
        _ = (2 * a * b) ^ 2 := by rw [sumSquare]
        _ = 4 * a ^ 2 * b ^ 2 := by ring
        _ = _ := by rw [square]; ring
    intro eq
    apply (show (-4 : K) ≠ 1 by norm_num)
    apply mul_right_cancel₀ nonzero
    calc
      _ = (a + b) ^ 4 := sumFourth.symm
      _ = a ^ 4 := eq
      _ = _ := (one_mul _).symm

/-- The proof applies to an exactly scaled weighted trace in the
original field. The cancellation is the literal input to the opposite
probe construction. -/
theorem caiFuWeightedTrace_nonaffine_or_cancel_of_overlap
    (P : Presentation 2) {arity : ℕ}
    (zero one trace : (Fin arity → Fin 2) → P.K)
    (weight scale common : P.K) (root : weight ^ 4 = 1) (scaleNe : scale ≠ 0)
    (zeroPhase : ∀ word, zero word ≠ 0 → zero word ^ 4 = common ^ 4)
    (onePhase : ∀ word, one word ≠ 0 → one word ^ 4 = common ^ 4)
    (read : ∀ word, trace word = scale * (zero word + weight * one word))
    (overlap single : Fin arity → Fin 2)
    (both : zero overlap ≠ 0 ∧ one overlap ≠ 0)
    (only : (zero single ≠ 0 ∧ one single = 0) ∨ (zero single = 0 ∧ one single ≠ 0)) :
    (¬ IsCFGWBinaryAffine Complex.I
      ((⟨arity, trace⟩ : SymPlGH.Statement.Signature P.K 2).map (presentationComplexEmbedding P))) ∨
        zero overlap + weight * one overlap = 0 := by
  let _ : CharZero P.K := algebraRat.charZero P.K
  by_cases cancel : zero overlap + weight * one overlap = 0
  · exact Or.inr cancel
  · left
    intro affine
    have weightNe : weight ≠ 0 := by
      intro h
      rw [h] at root
      norm_num at root
    have commonFourth : (weight * one overlap) ^ 4 = zero overlap ^ 4 := by
      rw [mul_pow, root, one_mul, onePhase overlap both.2, zeroPhase overlap both.1]
    have unequal := caiFuSameFourthPower_add_fourth_ne (zero overlap) (weight * one overlap) both.1 commonFourth
    have singletonValue : zero single + weight * one single ≠ 0 ∧
        (zero single + weight * one single) ^ 4 = common ^ 4 := by
      rcases only with ⟨live, absent⟩ | ⟨absent, live⟩
      · simpa only [absent, mul_zero, add_zero] using And.intro live (zeroPhase single live)
      · rw [absent, zero_add, mul_pow, root, one_mul]
        exact ⟨mul_ne_zero weightNe live, onePhase single live⟩
    have liveOverlap : trace overlap ≠ 0 := (read overlap).symm ▸ mul_ne_zero scaleNe cancel
    have liveSingle : trace single ≠ 0 := (read single).symm ▸ mul_ne_zero scaleNe singletonValue.1
    have equal := caiFuLiteralComplexAffine_nonzeroEntries_equal_fourthPower
      (presentationComplexEmbedding P) trace affine overlap single liveOverlap liveSingle
    rw [read overlap, read single, mul_pow, mul_pow, singletonValue.2, ← zeroPhase overlap both.1] at equal
    exact unequal (mul_left_cancel₀ (pow_ne_zero _ scaleNe) equal)

/-- The actual weighted cap reads the two literal fibres in the
same order, with its one common scalar. -/
theorem caiFuActualFreeUnaryCapAfterRotation_weightedValue
    (P : Presentation 2) (k steps : ℕ)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin (k + 2) => false))
    (probe : PaletteFormalBoundary P.palette (fun _ : Fin 1 => true))
    (weight scale : P.K)
    (probeRead : ∀ bit : Fin 2, probe.sourceValue ![bit] =
      scale * (if bit = 0 then 1 else weight))
    (word : Fin (k + 1) → Fin 2) :
    let entry (bit : Fin 2) :=
      source.sourceValue (rotateAssignmentN steps (Fin.append (m := k + 1) (n := 1) word ![bit]))
    (caiFuActualFreeUnaryCapAfterRotation P.palette k steps source probe).sourceValue word =
      scale * (entry 0 + weight * entry 1) := by
  rw [caiFuActualFreeUnaryCapAfterRotation_value, Fin.sum_univ_two, probeRead, probeRead]
  have oneNe : (1 : Fin 2) ≠ 0 := by decide
  simp only [ite_true, oneNe, ite_false, mul_one]
  ring

end SymPlGH.Bridge
