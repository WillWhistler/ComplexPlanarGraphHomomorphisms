module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPolynomialAffineParityConversion
public import SymPlGH.Problem.Binary.BinaryAffineSemanticSupport

/-!
# Literal affine classification of a ternary fourth-root phase

The three base squares give the mixed coefficients. An even mixed
coefficient and a vanishing third difference give the exact published
mod-four affine polynomial at all eight Boolean words.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open SymPlGH.GHStatement (IsCFGWBinaryAffine BinaryAffineSupport binaryWordBits)
open scoped BigOperators

/-- The mixed difference of one ordered binary restriction. -/
def caiFuBinaryPhaseDifference (phase : (Fin 2 → Fin 2) → ZMod 4) : ZMod 4 :=
  phase ![1,1] - phase ![1,0] - phase ![0,1] + phase ![0,0]

/-- The mixed difference after all three Boolean variables change. -/
def caiFuTernaryPhaseDifference (phase : (Fin 3 → Fin 2) → ZMod 4) : ZMod 4 :=
  phase ![1,1,1] - phase ![1,1,0] - phase ![1,0,1] - phase ![0,1,1] +
    phase ![1,0,0] + phase ![0,1,0] + phase ![0,0,1] - phase ![0,0,0]

private def evenCoefficient (value : ZMod 4) : ZMod 2 := if value = 2 then 1 else 0

private theorem evenCoefficient_lift : ∀ value : ZMod 4, 2 * value = 0 → evenLift (evenCoefficient value) = value := by
  decide

private theorem ternary_pairs : affinePolynomialPairs 3 = {((0,1) : Fin 3 × Fin 3), (0,2), (1,2)} := by
  decide

private def firstSecondDifference (phase : (Fin 3 → Fin 2) → ZMod 4) : ZMod 4 :=
  phase ![1,1,0] - phase ![1,0,0] - phase ![0,1,0] + phase ![0,0,0]

private def firstThirdDifference (phase : (Fin 3 → Fin 2) → ZMod 4) : ZMod 4 :=
  phase ![1,0,1] - phase ![1,0,0] - phase ![0,0,1] + phase ![0,0,0]

private def secondThirdDifference (phase : (Fin 3 → Fin 2) → ZMod 4) : ZMod 4 :=
  phase ![0,1,1] - phase ![0,1,0] - phase ![0,0,1] + phase ![0,0,0]

private def ternaryPolynomial (phase : (Fin 3 → Fin 2) → ZMod 4) : CaiFuAffinePolynomial 3 :=
  ⟨phase ![0,0,0],
   ![phase ![1,0,0] - phase ![0,0,0], phase ![0,1,0] - phase ![0,0,0], phase ![0,0,1] - phase ![0,0,0]],
   fun i j => if i = 0 then
     (if j = 1 then evenCoefficient (firstSecondDifference phase) else evenCoefficient (firstThirdDifference phase))
     else evenCoefficient (secondThirdDifference phase)⟩

private theorem ternaryPolynomial_rawExponent (phase : (Fin 3 → Fin 2) → ZMod 4)
    (firstSecond : 2 * firstSecondDifference phase = 0) (firstThird : 2 * firstThirdDifference phase = 0)
    (secondThird : 2 * secondThirdDifference phase = 0) (cubic : caiFuTernaryPhaseDifference phase = 0)
    (word : Fin 3 → Fin 2) : (ternaryPolynomial phase).rawExponent (binaryWordBits word) = phase word := by
  let first := evenCoefficient (firstSecondDifference phase)
  let second := evenCoefficient (firstThirdDifference phase)
  let third := evenCoefficient (secondThirdDifference phase)
  have expand (bits : Fin 3 → ZMod 2) : (ternaryPolynomial phase).rawExponent bits =
      phase ![0,0,0] +
        ((phase ![1,0,0] - phase ![0,0,0]) * z4OfF2 (bits 0) +
          ((phase ![0,1,0] - phase ![0,0,0]) * z4OfF2 (bits 1) +
            (phase ![0,0,1] - phase ![0,0,0]) * z4OfF2 (bits 2))) +
        (evenLift (first * bits 0 * bits 1) + (evenLift (second * bits 0 * bits 2) + evenLift (third * bits 1 * bits 2))) := by
    unfold CaiFuAffinePolynomial.rawExponent
    rw [Fin.sum_univ_three, ternary_pairs, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    change phase ![0,0,0] +
        ((phase ![1,0,0] - phase ![0,0,0]) * z4OfF2 (bits 0) +
          (phase ![0,1,0] - phase ![0,0,0]) * z4OfF2 (bits 1) +
          (phase ![0,0,1] - phase ![0,0,0]) * z4OfF2 (bits 2) +
        (evenLift (first * bits 0 * bits 1) +
          (evenLift (second * bits 0 * bits 2) + evenLift (third * bits 1 * bits 2)))) = _
    ring
  rw [expand]
  have firstLift : evenLift first = firstSecondDifference phase := evenCoefficient_lift _ firstSecond
  have secondLift : evenLift second = firstThirdDifference phase := evenCoefficient_lift _ firstThird
  have thirdLift : evenLift third = secondThirdDifference phase := evenCoefficient_lift _ secondThird
  have shape : ∀ word : Fin 3 → Fin 2, word = ![word 0,word 1,word 2] := by decide
  have bit0 : ∀ a b c : Fin 2, binaryWordBits ![a,b,c] 0 = if a = 1 then 1 else 0 := by decide
  have bit1 : ∀ a b c : Fin 2, binaryWordBits ![a,b,c] 1 = if b = 1 then 1 else 0 := by decide
  have bit2 : ∀ a b c : Fin 2, binaryWordBits ![a,b,c] 2 = if c = 1 then 1 else 0 := by decide
  rw [shape word]
  simp only [bit0, bit1, bit2]
  generalize word 0 = a
  generalize word 1 = b
  generalize word 2 = c
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [firstLift, secondLift, thirdLift, firstSecondDifference, firstThirdDifference, secondThirdDifference]
  all_goals try (ring; done)
  calc
    _ = phase ![1,1,1] - caiFuTernaryPhaseDifference phase := by
      unfold caiFuTernaryPhaseDifference
      ring
    _ = _ := by rw [cubic, sub_zero]

/-- The exact complex affine witness for a ternary table whose base
mixed coefficients are even and whose cubic coefficient is zero. -/
theorem caiFuTernaryPhase_literalComplexAffine
    (table : (Fin 3 → Fin 2) → ℂ) (scalar : ℂ) (phase : (Fin 3 → Fin 2) → ZMod 4)
    (read : ∀ word, table word = scalar * fourthPhase Complex.I (phase word))
    (firstSecond : 2 * (phase ![1,1,0] - phase ![1,0,0] - phase ![0,1,0] + phase ![0,0,0]) = 0)
    (firstThird : 2 * (phase ![1,0,1] - phase ![1,0,0] - phase ![0,0,1] + phase ![0,0,0]) = 0)
    (secondThird : 2 * (phase ![0,1,1] - phase ![0,1,0] - phase ![0,0,1] + phase ![0,0,0]) = 0)
    (cubic : caiFuTernaryPhaseDifference phase = 0) :
    IsCFGWBinaryAffine Complex.I (⟨3, table⟩ : SymPlGH.Statement.Signature ℂ 2) := by
  classical
  refine ⟨scalar, [], affinePolynomialTerms (ternaryPolynomial phase), ?_⟩
  intro word
  change Fin 3 → Fin 2 at word
  have whole : BinaryAffineSupport [] word := by intro row absent; cases absent
  change table word = if BinaryAffineSupport [] word then
    scalar * fourthPhase Complex.I (affineCoefficientRawExponent (affinePolynomialTerms (ternaryPolynomial phase))
      (binaryWordBits word)) else 0
  rw [ite_eq_left whole, affinePolynomialTerms_rawExponent,
    ternaryPolynomial_rawExponent phase firstSecond firstThird secondThird cubic]
  exact read word

end SymPlGH.Bridge
