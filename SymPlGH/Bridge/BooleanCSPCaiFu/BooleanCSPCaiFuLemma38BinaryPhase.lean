module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryPhaseAffine
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma38OppositeProbe
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma38OverlapCap
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualFirstZeroCap

/-!
# The full binary phase in Cai–Fu Lemma 3.8

Closing the first port with the inverse of its relative weight at
the zero tail doubles the first entry. An odd mixed coefficient
makes the second entry the sum of two perpendicular phases, so
their fourth powers differ.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.GHStatement (IsCFGWBinaryAffine)

/-- If every value embeds as a fixed nonzero scalar times `i` to the power of its phase, then the
    ratio of two values embeds as `i` to the power of the difference of their phases. -/
theorem cai_fu_complex_embedded_phase_ratio {K : Type} [Field K] {Word : Type}
    (embed : K →+* ℂ) (values : Word → K) (scalar : ℂ) (scalarNe : scalar ≠ 0)
    (phase : Word → ZMod 4) (read : ∀ word, embed (values word) = scalar * fourthPhase Complex.I (phase word))
    (x y : Word) : embed (values x / values y) = fourthPhase Complex.I (phase x - phase y) := by
  have hroot : fourthPhase Complex.I (phase y) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  rw [map_div₀, read, read, div_eq_iff (mul_ne_zero scalarNe hroot)]
  rw [mul_left_comm, ← fourthPhase_add Complex.I Complex.I_sq, sub_add_cancel]

private theorem fourthPhase_fourth (phase : ZMod 4) : fourthPhase Complex.I phase ^ 4 = 1 := by
  have root : Complex.I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Complex.I_sq]; norm_num
  change (Complex.I ^ phase.val) ^ 4 = 1
  rw [← pow_mul, Nat.mul_comm, pow_mul, root, one_pow]

/-- A binary phase obstruction gives a unary outside the affine class. -/
theorem CaiFuLemma38PinResources.binaryPhase_exists_outsideAffineUnary
    {P : Presentation 2} (resources : CaiFuLemma38PinResources P.palette)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (scalar : ℂ) (scalarNe : scalar ≠ 0) (phase : (Fin 2 → Fin 2) → ZMod 4)
    (read : ∀ word, presentationComplexEmbedding P (source.sourceValue word) =
      scalar * fourthPhase Complex.I (phase word))
    (outside : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source)) :
    ∃ unary : PaletteFormalBoundary P.palette (fun _ : Fin 1 => false),
      ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P unary) := by
  let _ : CharZero P.K := algebraRat.charZero P.K
  let embed := presentationComplexEmbedding P
  let a := source.sourceValue ![0,0]
  let b := source.sourceValue ![1,0]
  let c := source.sourceValue ![0,1]
  let d := source.sourceValue ![1,1]
  let weight := a / b
  have live (word : Fin 2 → Fin 2) : source.sourceValue word ≠ 0 := by
    apply (map_ne_zero embed).mp
    rw [read]
    exact mul_ne_zero scalarNe (pow_ne_zero _ Complex.I_ne_zero)
  have aLive : a ≠ 0 := live _
  have bLive : b ≠ 0 := live _
  have cLive : c ≠ 0 := live _
  have aRead : weight * b = a := div_mul_cancel₀ _ bLive
  have tail0 : ∀ bit : Fin 2, (Fin.cons bit ![0] : Fin 2 → Fin 2) = ![bit,0] := by decide
  have tail1 : ∀ bit : Fin 2, (Fin.cons bit ![1] : Fin 2 → Fin 2) = ![bit,1] := by decide
  obtain ⟨probe, scale, scaleNe, probeRead⟩ :=
    resources.firstProbe_of_fibreRatio 1 source ![0] weight
      (by rw [tail0]; exact bLive) (by rw [tail0, tail0]; exact aRead.symm)
  let unary := caiFuActualFreeUnaryCapAfterRotation P.palette 0 1 source probe
  have capRead (tail : Fin 1 → Fin 2) :
      unary.sourceValue tail = scale * (source.sourceValue (Fin.cons 0 tail) +
        weight * source.sourceValue (Fin.cons 1 tail)) := by
    rw [caiFuActualFreeUnaryCapAfterRotation_weightedValue P 0 1 source probe weight scale probeRead]
    dsimp only
    rw [cai_fu_rotate_last_bit_to_first, cai_fu_rotate_last_bit_to_first]
  have first : unary.sourceValue ![0] = scale * (2 * a) := by
    rw [capRead, tail0, tail0]
    change scale * (a + weight * b) = _
    rw [aRead, two_mul]
  let correction := weight * (d / c)
  have second : unary.sourceValue ![1] = scale * (c * (1 + correction)) := by
    rw [capRead, tail1, tail1]
    change scale * (c + weight * d) = _
    congr 1
    dsimp [correction]
    field_simp [cLive]
  let difference := caiFuBinaryPhaseDifference phase
  have odd : 2 * difference ≠ 0 := fun even =>
    outside ((caiFuBinaryPhase_literalComplexAffine_iff _ scalar phase scalarNe read).mpr even)
  have double : difference + difference = 2 :=
    (by decide : ∀ z : ZMod 4, 2 * z ≠ 0 → z + z = 2) _ odd
  have correctionRead : embed correction = fourthPhase Complex.I difference := by
    dsimp only [correction, weight]
    rw [map_mul, cai_fu_complex_embedded_phase_ratio embed source.sourceValue scalar scalarNe phase read,
      cai_fu_complex_embedded_phase_ratio embed source.sourceValue scalar scalarNe phase read,
      ← fourthPhase_add _ Complex.I_sq]
    congr 1
    unfold difference caiFuBinaryPhaseDifference
    ring
  have correctionSquare : correction ^ 2 = -1 := by
    apply embed.injective
    rw [map_pow, correctionRead, pow_two, ← fourthPhase_add _ Complex.I_sq, double, map_neg, map_one,
      fourthPhase_two _ Complex.I_sq]
  have sumSquare : (1 + correction) ^ 2 = 2 * correction := by linear_combination correctionSquare
  have sumFourth : (1 + correction) ^ 4 = -4 := by
    calc
      _ = ((1 + correction) ^ 2) ^ 2 := by ring
      _ = (2 * correction) ^ 2 := by rw [sumSquare]
      _ = 4 * correction ^ 2 := by ring
      _ = _ := by rw [correctionSquare]; norm_num
  have same : c ^ 4 = a ^ 4 := by
    apply embed.injective
    rw [map_pow, map_pow]
    change (presentationComplexEmbedding P (source.sourceValue ![0,1])) ^ 4 =
      (presentationComplexEmbedding P (source.sourceValue ![0,0])) ^ 4
    rw [read, read, mul_pow, mul_pow, fourthPhase_fourth, fourthPhase_fourth]
  have firstLive : unary.sourceValue ![0] ≠ 0 := first.symm ▸ mul_ne_zero scaleNe (mul_ne_zero two_ne_zero aLive)
  have secondLive : unary.sourceValue ![1] ≠ 0 := by
    rw [second]
    refine mul_ne_zero scaleNe (mul_ne_zero cLive (fun zero => ?_))
    rw [zero] at sumFourth
    norm_num at sumFourth
  refine ⟨unary, fun affine => ?_⟩
  have powers := caiFuLiteralComplexAffine_nonzeroEntries_equal_fourthPower embed unary.sourceValue
    affine ![0] ![1] firstLive secondLive
  rw [first, second, mul_pow, mul_pow, mul_pow, mul_pow, sumFourth, same] at powers
  have contradict := mul_left_cancel₀ (pow_ne_zero _ scaleNe) powers
  have numbers : (16 : P.K) = -4 := by
    apply mul_right_cancel₀ (pow_ne_zero _ aLive)
    calc
      _ = (2 : P.K) ^ 4 * a ^ 4 := by norm_num
      _ = a ^ 4 * (-4) := contradict
      _ = _ := mul_comm _ _
  norm_num at numbers

end SymPlGH.Bridge
