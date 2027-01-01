module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualFirstSign
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualIndicatorDescent
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuEvenSourceZeroFace
public import SymPlGH.Problem.Binary.BinarySignedSupportDescent
public import SymPlGH.Problem.Binary.BinaryAffineXorShift

/-!
# Actual descent of a signed signature with nonaffine support

The cyclic zero cap and two parity merges are realized over one
original palette. The table proof divides by the appropriate exact
scalar before applying the complex affine class.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu SymPlGH.Diagram.OrderedGadget
open SymPlGH.GHStatement (IsCFGWBinaryAffine IsBinaryAffineSupport)

/-- The signed descent uses a zero cap, a sum or a difference of
two original coefficients. The actual sign scale is kept separate. -/
theorem caiFuActualSignedSupportDescent_linearCombination_of_leftGates (P : Presentation 2) (n : ℕ) (positive : 0 < n)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin (n + 2) => false))
    (wire : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (leftPin : PaletteFormalBoundary P.palette (fun _ : Fin 1 => true))
    (parity : PaletteFormalBoundary P.palette (fun _ : Fin 3 => true))
    (sign : PaletteFormalBoundary P.palette (fun _ : Fin 2 => true))
    (wireValue : ∀ a b : Fin 2, wire.sourceValue ![a,b] = if a = b then 1 else 0)
    (pinValue : ∀ a : Fin 2, leftPin.sourceValue (fun _ : Fin 1 => a) = if a = 0 then 1 else 0)
    (parityValue : ∀ output x y : Fin 2, parity.sourceValue ![output,x,y] =
      if (x.val + y.val + output.val) % 2 = 0 then 1 else 0)
    (scale : P.K) (scaleNonzero : scale ≠ 0)
    (signValue : ∀ a b : Fin 2, sign.sourceValue ![a,b] =
      if a = b then (if a = 0 then scale else -scale) else 0)
    (vacuum : source.sourceValue (fun _ => 0) ≠ 0)
    (magnitudes : ∀ word, source.sourceValue word ≠ 0 →
      ‖presentationComplexEmbedding P (source.sourceValue word / source.sourceValue (fun _ => 0))‖ = 1)
    (even : ∀ word, booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0)
    (nonaffineSupport : ¬ IsBinaryAffineSupport ⟨n + 2, source.sourceValue⟩) :
    ∃ child : PaletteFormalBoundary P.palette (fun _ : Fin (n + 1) => false),
      (¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P child)) ∧
      (∀ word, booleanHammingWeight word % 2 ≠ 0 → child.sourceValue word = 0) ∧
      ∃ factor : P.K, factor ≠ 0 ∧ ∀ word,
        ∃ (first last : Fin (n + 2) → Fin 2) (sign : P.K),
          (sign = 0 ∨ sign = 1 ∨ sign = -1) ∧
          child.sourceValue word = factor * (source.sourceValue first + sign * source.sourceValue last) := by
  let embed := presentationComplexEmbedding P
  let pivot := embed (source.sourceValue (fun _ => 0))
  let normalized := fun word => embed (source.sourceValue word) / pivot
  have pivotNonzero : pivot ≠ 0 := (map_ne_zero embed).mpr vacuum
  have normalizedNonzero (word : Fin (n + 2) → Fin 2) :
      normalized word ≠ 0 ↔ source.sourceValue word ≠ 0 := by
    constructor
    · intro keeps zero
      simp [normalized, zero] at keeps
    · intro keeps
      exact div_ne_zero ((map_ne_zero embed).mpr keeps) pivotNonzero
  have normVacuum : normalized (fun _ => 0) ≠ 0 := (normalizedNonzero _).mpr vacuum
  have normMagnitude (word : Fin (n + 2) → Fin 2) (nonzero : normalized word ≠ 0) :
      ‖normalized word‖ = 1 := by
    simpa only [map_div₀] using magnitudes word ((normalizedNonzero word).mp nonzero)
  have normSupport : ¬ IsBinaryAffineSupport ⟨n + 2, normalized⟩ := by
    rintro ⟨rows, exactRows⟩
    apply nonaffineSupport
    exact ⟨rows, fun word => (normalizedNonzero word).symm.trans (exactRows word)⟩
  obtain ⟨shift, choice⟩ := caiFuSignedSupport_zeroCap_or_merge normalized normMagnitude normVacuum normSupport
  let rotated := (source.rotateN shift.val).relabelColour (caiFuAllNegative_rotateWord shift.val (n + 2))
  have rotateValue (word : Fin (n + 2) → Fin 2) :
      rotated.sourceValue word = source.sourceValue (word ∘ finCycle shift) := by
    dsimp only [rotated]
    rw [PaletteFormalBoundary.sourceValue_relabelColour, PaletteFormalBoundary.sourceValue_rotateN,
      rotateAssignmentN_eq_finCycle]
  have rotEven (word : Fin (n + 2) → Fin 2) (odd : booleanHammingWeight word % 2 ≠ 0) :
      rotated.sourceValue word = 0 := by
    dsimp only [rotated]
    rw [PaletteFormalBoundary.sourceValue_relabelColour, PaletteFormalBoundary.sourceValue_rotateN]
    exact even _ (by rwa [booleanHammingWeight_rotateAssignmentN])
  have transferNonaffine
      (child : PaletteFormalBoundary P.palette (fun _ : Fin (n + 1) => false))
      (divisor : ℂ) (table : (Fin (n + 1) → Fin 2) → ℂ)
      (value : ∀ word, embed (child.sourceValue word) / divisor = table word)
      (nonaffine : ¬ IsCFGWBinaryAffine Complex.I ⟨n + 1, table⟩) :
      ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P child) := by
    intro affine
    have divided := affine.divide Complex.I (caiFuComplexBoundarySignature P child) divisor
    change IsCFGWBinaryAffine Complex.I
      ⟨n + 1, fun word => embed (child.sourceValue word) / divisor⟩ at divided
    rw [funext value] at divided
    exact nonaffine divided
  rcases choice with capNonaffine | mergeNonaffine | signedNonaffine
  · let child := caiFuActualFirstZeroCap n rotated leftPin
    have cap := caiFuActualFirstZeroCap_value n rotated leftPin pinValue
    refine ⟨child, transferNonaffine child pivot _ (fun word => ?_) capNonaffine, ?_, 1, one_ne_zero, ?_⟩
    · rw [cap, rotateValue]
    · intro word odd
      rw [cap]
      exact rotEven _ (by simpa [booleanHammingWeight, Fin.sum_univ_succ] using odd)
    · intro word
      refine ⟨Fin.cons 0 word ∘ finCycle shift, fun _ => 0, 0, Or.inl rfl, ?_⟩
      rw [cap, rotateValue, zero_mul, add_zero, one_mul]
  · let child := caiFuActualAdjacentParityMergeRightBoundary n positive 0 rotated parity wire
    have merge (word : Fin (n + 1) → Fin 2) :
        child.sourceValue word = caiFuXorMergeValue rotated.sourceValue word := by
      have value := caiFuActualAdjacentParityMergeRightBoundary_xor n positive 0 rotated parity
        parityValue wire wireValue (Fin.tail word) (word 0)
      simpa only [Fin.cons_self_tail, rotateAssignmentN_zero, caiFuXorMergeValue,
        caiFuXorMergeLift, zero_add] using value
    refine ⟨child, transferNonaffine child pivot _ (fun word => ?_) mergeNonaffine, ?_, 1, one_ne_zero, ?_⟩
    · rw [merge, caiFuXorMergeValue, map_add, add_div, rotateValue, rotateValue]
      rfl
    · intro word odd
      rw [merge]
      exact caiFuXorMergeValue_parity rotated.sourceValue 0 rotEven word odd
    · intro word
      refine ⟨caiFuXorMergeLift 0 word ∘ finCycle shift,
        caiFuXorMergeLift 1 word ∘ finCycle shift, 1, Or.inr (Or.inl rfl), ?_⟩
      rw [merge, caiFuXorMergeValue, rotateValue, rotateValue, one_mul, one_mul]
  · obtain ⟨child, signMerge⟩ := caiFuActualSignedParityMergeRight_value_of_leftGates n positive rotated
      wire parity sign wireValue parityValue scale signValue
    refine ⟨child, transferNonaffine child (embed scale * pivot) _ (fun word => ?_) signedNonaffine,
      ?_, scale, scaleNonzero, ?_⟩
    · have hs : embed scale ≠ 0 := (map_ne_zero embed).mpr scaleNonzero
      rw [signMerge, map_mul, mul_div_mul_left _ _ hs, caiFuSignedXorMergeValue, map_sub, sub_div,
        rotateValue, rotateValue]
      rfl
    · intro word odd
      rw [signMerge, caiFuSignedXorMergeValue_parity rotated.sourceValue 0 rotEven word odd, mul_zero]
    · intro word
      refine ⟨caiFuXorMergeLift 0 word ∘ finCycle shift, caiFuXorMergeLift 1 word ∘ finCycle shift,
        -1, Or.inr (Or.inr rfl), ?_⟩
      rw [signMerge, caiFuSignedXorMergeValue, rotateValue, rotateValue, neg_one_mul, sub_eq_add_neg]

/-- The signed support descent with the parity and copy resources
used by the even-source hardness proof. -/
theorem caiFuActualSignedSupportDescent_linearCombination (P : Presentation 2) (n : ℕ) (positive : 0 < n)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin (n + 2) => false))
    (eqFour : PaletteFormalBoundary P.palette (fun _ : Fin 4 => true))
    (wire : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (pin : PaletteFormalBoundary P.palette (fun _ : Fin 1 => false))
    (parity : PaletteFormalBoundary P.palette (fun _ : Fin 3 => false))
    (sign : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (copyValue : eqFour.sourceValue = (caiFuCopySignature (F := P.K) 4).table)
    (wireValue : ∀ a b : Fin 2, wire.sourceValue ![a,b] = if a = b then 1 else 0)
    (pinValue : ∀ a : Fin 2, pin.sourceValue ![a] = if a = 0 then 1 else 0)
    (parityValue : parity.sourceValue = (caiFuEvenParitySignature (F := P.K) 3).table)
    (scale : P.K) (scaleNonzero : scale ≠ 0)
    (signValue : ∀ a b : Fin 2, sign.sourceValue ![a,b] =
      if a = b then (if a = 0 then scale else -scale) else 0)
    (vacuum : source.sourceValue (fun _ => 0) ≠ 0)
    (magnitudes : ∀ word, source.sourceValue word ≠ 0 →
      ‖presentationComplexEmbedding P (source.sourceValue word / source.sourceValue (fun _ => 0))‖ = 1)
    (even : ∀ word, booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0)
    (nonaffineSupport : ¬ IsBinaryAffineSupport ⟨n + 2, source.sourceValue⟩) :
    ∃ child : PaletteFormalBoundary P.palette (fun _ : Fin (n + 1) => false),
      (¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P child)) ∧
      (∀ word, booleanHammingWeight word % 2 ≠ 0 → child.sourceValue word = 0) ∧
      ∃ factor : P.K, factor ≠ 0 ∧ ∀ word,
        ∃ (first last : Fin (n + 2) → Fin 2) (sign : P.K),
          (sign = 0 ∨ sign = 1 ∨ sign = -1) ∧
          child.sourceValue word = factor * (source.sourceValue first + sign * source.sourceValue last) := by
  let caps := caiFuTernaryParityTransferCaps eqFour wire copyValue wireValue
  let evenGate := caiFuActualLeftTernaryOfRight caps parity
  let firstSign := caiFuActualLeftBinaryOfRight caps sign
  have firstSignValue (a b : Fin 2) : firstSign.sourceValue ![a,b] =
      if a = b then (if a = 0 then scale else -scale) else 0 := by
    change (caiFuActualLeftBinaryOfRight caps sign).sourceValue ![a,b] = _
    rw [caiFuActualLeftBinaryOfRight_value, signValue]
  exact caiFuActualSignedSupportDescent_linearCombination_of_leftGates P n positive source wire
    (caiFuEvenSourceLeftZeroPin eqFour wire pin) evenGate firstSign wireValue
    (caiFuEvenSourceLeftZeroPin_value eqFour wire pin copyValue wireValue pinValue)
    (caiFuActualLeftTernaryOfRight_ternaryTable caps parity (fun bits => congrFun parityValue bits))
    scale scaleNonzero firstSignValue vacuum magnitudes even nonaffineSupport

/-- The nonaffine-support part of Cai–Fu Lemma 4.8, using actual
right parity and sign gadgets. Equal magnitudes are expressed in the
fixed complex embedding relative to the nonzero source vacuum. -/
theorem cai_fu_actual_signed_support_descent (P : Presentation 2) (n : ℕ) (positive : 0 < n)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin (n + 2) => false))
    (eqFour : PaletteFormalBoundary P.palette (fun _ : Fin 4 => true))
    (wire : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (pin : PaletteFormalBoundary P.palette (fun _ : Fin 1 => false))
    (parity : PaletteFormalBoundary P.palette (fun _ : Fin 3 => false))
    (sign : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (copyValue : eqFour.sourceValue = (caiFuCopySignature (F := P.K) 4).table)
    (wireValue : ∀ a b : Fin 2, wire.sourceValue ![a,b] = if a = b then 1 else 0)
    (pinValue : ∀ a : Fin 2, pin.sourceValue ![a] = if a = 0 then 1 else 0)
    (parityValue : parity.sourceValue = (caiFuEvenParitySignature (F := P.K) 3).table)
    (scale : P.K) (scaleNonzero : scale ≠ 0)
    (signValue : ∀ a b : Fin 2, sign.sourceValue ![a,b] =
      if a = b then (if a = 0 then scale else -scale) else 0)
    (vacuum : source.sourceValue (fun _ => 0) ≠ 0)
    (magnitudes : ∀ word, source.sourceValue word ≠ 0 →
      ‖presentationComplexEmbedding P (source.sourceValue word / source.sourceValue (fun _ => 0))‖ = 1)
    (even : ∀ word, booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0)
    (nonaffineSupport : ¬ IsBinaryAffineSupport ⟨n + 2, source.sourceValue⟩) :
    ∃ child : PaletteFormalBoundary P.palette (fun _ : Fin (n + 1) => false),
      (¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P child)) ∧
      ∀ word, booleanHammingWeight word % 2 ≠ 0 → child.sourceValue word = 0 := by
  obtain ⟨child, outside, childEven, _⟩ :=
    caiFuActualSignedSupportDescent_linearCombination P n positive source eqFour wire pin parity sign
      copyValue wireValue pinValue parityValue scale scaleNonzero signValue vacuum magnitudes even nonaffineSupport
  exact ⟨child, outside, childEven⟩

end SymPlGH.Bridge
