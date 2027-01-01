module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTernaryPhaseAffine
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAffineParityPolynomialConversion
public import SymPlGH.Core.Boolean.BooleanModFourPhaseInjective

/-!
# The mixed coefficient of a full binary phase

For a nonzero scalar times four fourth roots, affine membership
requires exactly that the mixed mod-four coefficient be even.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open SymPlGH.GHStatement (IsCFGWBinaryAffine BinaryAffineSupport binaryWordBits)

private theorem binaryPolynomial_eval (coeff : CaiFuAffinePolynomial 2)
    (x y : Fin 2) :
    coeff.rawExponent (binaryWordBits ![x,y]) =
      coeff.constant +
        (coeff.unary 0 * z4OfF2 (if x = 1 then 1 else 0) +
         coeff.unary 1 * z4OfF2 (if y = 1 then 1 else 0) +
         evenLift (coeff.cross 0 1 * (if x = 1 then 1 else 0) * (if y = 1 then 1 else 0))) := by
  have pairs : affinePolynomialPairs 2 = {((0,1) : Fin 2 × Fin 2)} := by decide
  simp [CaiFuAffinePolynomial.rawExponent, Fin.sum_univ_two, pairs, binaryWordBits]
  rfl

private theorem binaryPolynomial_mixed (coeff : CaiFuAffinePolynomial 2) :
    caiFuBinaryPhaseDifference (fun word => coeff.rawExponent (binaryWordBits word)) =
      evenLift (coeff.cross 0 1) := by
  norm_num [caiFuBinaryPhaseDifference, binaryPolynomial_eval, Fin.zero_ne_one]
  ring

/-- A binary table given by a scalar and a `ZMod 4` phase is complex affine exactly when the phase
    is affine. -/
theorem caiFuBinaryPhase_literalComplexAffine_iff
    (table : (Fin 2 → Fin 2) → ℂ) (scalar : ℂ) (phase : (Fin 2 → Fin 2) → ZMod 4)
    (scalarNe : scalar ≠ 0)
    (read : ∀ word, table word = scalar * fourthPhase Complex.I (phase word)) :
    IsCFGWBinaryAffine Complex.I (⟨2, table⟩ : SymPlGH.Statement.Signature ℂ 2) ↔
      2 * caiFuBinaryPhaseDifference phase = 0 := by
  classical
  constructor
  · rintro ⟨scale, rows, terms, exactTable⟩
    change List (AffineParityCoefficientTerm 2) at terms
    let poly := affineCoefficientPolynomial terms
    let exponent (word : Fin 2 → Fin 2) := poly.rawExponent (binaryWordBits word)
    have readPoly (word : Fin 2 → Fin 2) :
        table word = scale * fourthPhase Complex.I (exponent word) := by
      have value := exactTable word
      change table word = if BinaryAffineSupport rows word then
        scale * fourthPhase Complex.I (affineCoefficientRawExponent terms (binaryWordBits word))
        else 0 at value
      have inside : BinaryAffineSupport rows word := by
        by_contra outside
        rw [ite_eq_right outside, read word] at value
        exact mul_ne_zero scalarNe (pow_ne_zero _ Complex.I_ne_zero) value
      rw [ite_eq_left inside, ← affineCoefficientPolynomial_rawExponent] at value
      exact value
    let zero : Fin 2 → Fin 2 := ![0,0]
    let shift := phase zero - exponent zero
    have scaleRead : scale = scalar * fourthPhase Complex.I shift := by
      apply mul_right_cancel₀ (pow_ne_zero (exponent zero).val Complex.I_ne_zero)
      change scale * fourthPhase Complex.I (exponent zero) =
        (scalar * fourthPhase Complex.I shift) * fourthPhase Complex.I (exponent zero)
      rw [← readPoly zero, read zero, mul_assoc, ← fourthPhase_add _ Complex.I_sq]
      simp [shift]
    have readPhase (word : Fin 2 → Fin 2) : phase word = shift + exponent word := by
      have value := (read word).symm.trans (readPoly word)
      rw [scaleRead, mul_assoc, ← fourthPhase_add _ Complex.I_sq] at value
      exact fourthPhase_injective Complex.I Complex.I_sq (mul_left_cancel₀ scalarNe value)
    have difference : caiFuBinaryPhaseDifference phase = caiFuBinaryPhaseDifference exponent := by
      unfold caiFuBinaryPhaseDifference
      rw [readPhase ![1,1], readPhase ![1,0], readPhase ![0,1], readPhase ![0,0]]
      ring
    first | rw [difference, binaryPolynomial_mixed] | (rw [difference]; dsimp only; rw [binaryPolynomial_mixed])
    exact (by decide : ∀ bit : ZMod 2, 2 * evenLift bit = 0) _
  · intro even
    let diff := caiFuBinaryPhaseDifference phase
    let cross : ZMod 2 := if diff = 2 then 1 else 0
    have crossRead : evenLift cross = diff :=
      (by decide : ∀ z : ZMod 4, 2 * z = 0 → evenLift (if z = 2 then 1 else 0) = z) diff even
    let poly : CaiFuAffinePolynomial 2 :=
      ⟨phase ![0,0], ![phase ![1,0] - phase ![0,0], phase ![0,1] - phase ![0,0]],
        fun _ _ => cross⟩
    refine ⟨scalar, [], affinePolynomialTerms poly, ?_⟩
    intro word
    change Fin 2 → Fin 2 at word
    have support : BinaryAffineSupport [] word := by intro row absent; cases absent
    change table word = if BinaryAffineSupport [] word then
      scalar * fourthPhase Complex.I (affineCoefficientRawExponent (affinePolynomialTerms poly) (binaryWordBits word))
      else 0
    rw [ite_eq_left support, affinePolynomialTerms_rawExponent, read word]
    congr 2
    have shape : ∀ value : Fin 2 → Fin 2, value = ![value 0, value 1] := by decide
    rw [shape word, binaryPolynomial_eval]
    have x : word 0 = 0 ∨ word 0 = 1 := by omega
    have y : word 1 = 0 ∨ word 1 = 1 := by omega
    rcases x with x | x <;> rcases y with y | y <;>
      simp [poly, x, y, crossRead, diff, caiFuBinaryPhaseDifference]
    all_goals ring

end SymPlGH.Bridge
