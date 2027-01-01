module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma38BinaryPhase
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAffineSupportTripleXor

/-!
# The cubic phase in Cai–Fu Lemma 3.8

If all binary faces are affine, the first-bit relative phase
differs from its vacuum value only by signs. An outside-affine
cubic phase has an odd number of negative signs. One of the two
opposite actual probes therefore leaves exactly three live entries.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.GHStatement (IsCFGWBinaryAffine binaryXor)

private theorem ternary_fibre_words :
    (∀ bit : Fin 2, ∀ word : Fin 2 → Fin 2,
      caiFuSelectedRightFibreWord 2 0 bit word = ![bit, word 0, word 1]) ∧
    (∀ bit : Fin 2, ∀ word : Fin 2 → Fin 2,
      caiFuSelectedRightFibreWord 2 1 bit word = ![word 1, bit, word 0]) ∧
    (∀ bit : Fin 2, ∀ word : Fin 2 → Fin 2,
      caiFuSelectedRightFibreWord 2 2 bit word = ![word 0, word 1, bit]) := by
  decide

private theorem binaryThreeLive_not_affine
    (P : Presentation 2) (source : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (first second third missing : Fin 2 → Fin 2)
    (fourth : binaryXor (binaryXor first second) third = missing)
    (firstLive : source.sourceValue first ≠ 0) (secondLive : source.sourceValue second ≠ 0)
    (thirdLive : source.sourceValue third ≠ 0) (absent : source.sourceValue missing = 0) :
    ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source) := by
  intro inside
  let f := caiFuComplexBoundarySignature P source
  let embed := presentationComplexEmbedding P
  have present (word : Fin 2 → Fin 2) (live : source.sourceValue word ≠ 0) : f.table word ≠ 0 :=
    (map_ne_zero embed).mpr live
  have support := inside.is_binary_affine_support Complex.I Complex.I_sq f ⟨first, present first firstLive⟩
  have live := support.triple_xor f first second third (present first firstLive) (present second secondLive)
    (present third thirdLive)
  change embed (source.sourceValue (binaryXor (binaryXor first second) third)) ≠ 0 at live
  apply live
  rw [fourth, absent, map_zero]

/-- A ternary phase obstruction gives a binary outside the affine class. -/
theorem CaiFuLemma38PinResources.ternaryPhase_exists_outsideAffineBinary
    {P : Presentation 2} (resources : CaiFuLemma38PinResources P.palette)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 3 => false))
    (scalar : ℂ) (scalarNe : scalar ≠ 0) (phase : (Fin 3 → Fin 2) → ZMod 4)
    (read : ∀ word, presentationComplexEmbedding P (source.sourceValue word) =
      scalar * fourthPhase Complex.I (phase word))
    (sections : ∀ slot bit, IsCFGWBinaryAffine Complex.I (caiFuSelectedFibreSignature P 1 source slot bit))
    (outside : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source)) :
    ∃ child : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false),
      ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P child) := by
  let _ : CharZero P.K := algebraRat.charZero P.K
  let embed := presentationComplexEmbedding P
  have consPair : ∀ a b c : Fin 2, (Fin.cons a ![b,c] : Fin 3 → Fin 2) = ![a,b,c] := by decide
  have evenFace (slot : Fin 3) (bit : Fin 2) :
      2 * caiFuBinaryPhaseDifference (fun tail => phase (caiFuSelectedRightFibreWord 2 slot bit tail)) = 0 :=
    (caiFuBinaryPhase_literalComplexAffine_iff _ scalar _ scalarNe
      (fun tail => read (caiFuSelectedRightFibreWord 2 slot bit tail))).mp (sections slot bit)
  have even01 : 2 * (phase ![1,1,0] - phase ![1,0,0] - phase ![0,1,0] + phase ![0,0,0]) = 0 := by
    simpa only [caiFuBinaryPhaseDifference, ternary_fibre_words.2.2, Matrix.cons_val_zero, Matrix.cons_val_one]
      using evenFace 2 0
  have even02 (middle : Fin 2) :
      2 * (phase ![1,middle,1] - phase ![1,middle,0] - phase ![0,middle,1] + phase ![0,middle,0]) = 0 := by
    have reversed := evenFace 1 middle
    simp only [caiFuBinaryPhaseDifference, ternary_fibre_words.2.1, Matrix.cons_val_zero, Matrix.cons_val_one] at reversed
    linear_combination reversed
  have even12 : 2 * (phase ![0,1,1] - phase ![0,1,0] - phase ![0,0,1] + phase ![0,0,0]) = 0 := by
    simpa only [caiFuBinaryPhaseDifference, ternary_fibre_words.1, Matrix.cons_val_zero, Matrix.cons_val_one]
      using evenFace 0 0
  have cubic : caiFuTernaryPhaseDifference phase ≠ 0 := fun zero =>
    outside (caiFuTernaryPhase_literalComplexAffine _ scalar phase read even01 (even02 0) even12 zero)
  let zero : Fin 2 → Fin 2 := ![0,0]
  let a : Fin 2 → Fin 2 := ![1,0]
  let b : Fin 2 → Fin 2 := ![0,1]
  let c : Fin 2 → Fin 2 := ![1,1]
  let difference (tail : Fin 2 → Fin 2) :=
    (phase (Fin.cons 1 tail) - phase (Fin.cons 0 tail)) -
      (phase (Fin.cons 1 zero) - phase (Fin.cons 0 zero))
  have atZero : difference zero = 0 := sub_self _
  have evenA : 2 * difference a = 0 := by
    simp only [difference, a, zero, consPair]
    linear_combination even01
  have evenB : 2 * difference b = 0 := by
    simp only [difference, b, zero, consPair]
    linear_combination even02 0
  have evenC : 2 * difference c = 0 := by
    simp only [difference, c, zero, consPair]
    linear_combination even02 1 + even01
  have signDefect : difference c - difference a - difference b ≠ 0 := by
    intro identity
    apply cubic
    simp only [difference, a, b, c, zero, consPair] at identity
    unfold caiFuTernaryPhaseDifference
    linear_combination identity
  have cases : (difference a = 2 ∧ difference b = 0 ∧ difference c = 0) ∨
      (difference a = 0 ∧ difference b = 2 ∧ difference c = 0) ∨
      (difference a = 0 ∧ difference b = 0 ∧ difference c = 2) ∨
      (difference a = 2 ∧ difference b = 2 ∧ difference c = 2) :=
    (by decide : ∀ p q r : ZMod 4, 2 * p = 0 → 2 * q = 0 → 2 * r = 0 → r - p - q ≠ 0 →
      (p = 2 ∧ q = 0 ∧ r = 0) ∨ (p = 0 ∧ q = 2 ∧ r = 0) ∨
        (p = 0 ∧ q = 0 ∧ r = 2) ∨ (p = 2 ∧ q = 2 ∧ r = 2)) _ _ _ evenA evenB evenC signDefect
  let low (tail : Fin 2 → Fin 2) := source.sourceValue (Fin.cons 0 tail)
  let high (tail : Fin 2 → Fin 2) := source.sourceValue (Fin.cons 1 tail)
  let weight := low zero / high zero
  have live (word : Fin 3 → Fin 2) : source.sourceValue word ≠ 0 := by
    apply (map_ne_zero embed).mp
    rw [read]
    exact mul_ne_zero scalarNe (pow_ne_zero _ Complex.I_ne_zero)
  have atWeight : weight * high zero = low zero := div_mul_cancel₀ _ (live _)
  have weighted (tail : Fin 2 → Fin 2) :
      embed (weight * high tail) = embed (low tail) * fourthPhase Complex.I (difference tail) := by
    have ratio : embed (weight * (high tail / low tail)) = fourthPhase Complex.I (difference tail) := by
      dsimp only [weight, low, high, difference]
      rw [map_mul, cai_fu_complex_embedded_phase_ratio embed source.sourceValue scalar scalarNe phase read,
        cai_fu_complex_embedded_phase_ratio embed source.sourceValue scalar scalarNe phase read,
        ← fourthPhase_add _ Complex.I_sq]
      congr 1
      ring
    rw [← mul_div_assoc, map_div₀] at ratio
    exact (div_eq_iff ((map_ne_zero embed).mpr (live _))).mp ratio |>.trans (mul_comm _ _)
  have positive (tail : Fin 2 → Fin 2) (sign : difference tail = 0) : weight * high tail = low tail := by
    apply embed.injective
    rw [weighted, sign, fourthPhase_zero, mul_one]
  have negative (tail : Fin 2 → Fin 2) (sign : difference tail = 2) : weight * high tail = -low tail := by
    apply embed.injective
    rw [weighted, sign, fourthPhase_two _ Complex.I_sq, mul_neg_one, map_neg]
  have capRead
      (probe : PaletteFormalBoundary P.palette (fun _ : Fin 1 => true)) (w scale : P.K)
      (readProbe : ∀ bit : Fin 2, probe.sourceValue ![bit] = scale * (if bit = 0 then 1 else w))
      (tail : Fin 2 → Fin 2) :
      (caiFuActualFreeUnaryCapAfterRotation P.palette 1 2 source probe).sourceValue tail =
        scale * (low tail + w * high tail) := by
    rw [caiFuActualFreeUnaryCapAfterRotation_weightedValue P 1 2 source probe w scale readProbe]
    dsimp only
    rw [cai_fu_rotate_last_bit_to_first, cai_fu_rotate_last_bit_to_first]
  obtain ⟨probe, scale, scaleNe, readProbe⟩ :=
    resources.firstProbe_of_fibreRatio 2 source zero weight (live _) atWeight.symm
  let cap := caiFuActualFreeUnaryCapAfterRotation P.palette 1 2 source probe
  have capLive (tail : Fin 2 → Fin 2) (sign : difference tail = 0) : cap.sourceValue tail ≠ 0 := by
    rw [capRead probe weight scale readProbe, positive tail sign, ← two_mul]
    exact mul_ne_zero scaleNe (mul_ne_zero two_ne_zero (live _))
  have capAbsent (tail : Fin 2 → Fin 2) (sign : difference tail = 2) : cap.sourceValue tail = 0 := by
    rw [capRead probe weight scale readProbe, negative tail sign, add_neg_cancel, mul_zero]
  rcases cases with ha | hb | hc | hall
  · exact ⟨cap, binaryThreeLive_not_affine P cap zero b c a (by decide)
      (capLive zero atZero) (capLive b ha.2.1) (capLive c ha.2.2) (capAbsent a ha.1)⟩
  · exact ⟨cap, binaryThreeLive_not_affine P cap zero a c b (by decide)
      (capLive zero atZero) (capLive a hb.1) (capLive c hb.2.2) (capAbsent b hb.2.1)⟩
  · exact ⟨cap, binaryThreeLive_not_affine P cap zero a b c (by decide)
      (capLive zero atZero) (capLive a hc.1) (capLive b hc.2.1) (capAbsent c hc.2.2)⟩
  · have cancelled : low a + weight * high a = 0 := by rw [negative a hall.1, add_neg_cancel]
    obtain ⟨other, otherScale, otherNe, otherRead⟩ :=
      resources.oppositeProbe_of_cancellation 2 source a weight (live _) cancelled
    let otherCap := caiFuActualFreeUnaryCapAfterRotation P.palette 1 2 source other
    have otherLive (tail : Fin 2 → Fin 2) (sign : difference tail = 2) : otherCap.sourceValue tail ≠ 0 := by
      rw [capRead other (-weight) otherScale otherRead, neg_mul, negative tail sign, neg_neg, ← two_mul]
      exact mul_ne_zero otherNe (mul_ne_zero two_ne_zero (live _))
    have otherAbsent : otherCap.sourceValue zero = 0 := by
      rw [capRead other (-weight) otherScale otherRead, neg_mul, positive zero atZero, add_neg_cancel, mul_zero]
    exact ⟨otherCap, binaryThreeLive_not_affine P otherCap a b c zero (by decide)
      (otherLive a hall.1) (otherLive b hall.2.1) (otherLive c hall.2.2) otherAbsent⟩

end SymPlGH.Bridge
