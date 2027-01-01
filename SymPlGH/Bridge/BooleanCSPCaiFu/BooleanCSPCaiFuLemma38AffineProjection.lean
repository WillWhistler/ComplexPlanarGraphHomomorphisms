module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma38OverlapCap
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAffineSupportProjection
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualFirstZeroCap
public import SymPlGH.Problem.Binary.BinaryAffineXorShift

/-!
# Delete a dependent port in Cai–Fu Lemma 3.8

On an affine support, a dependent bit has at most one live fibre.
Its weighted cap introduces only a known fourth-root phase on that
bit. The phase of an affine cap would extend to the original support
by restoring this phase and the cap scalar.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.GHStatement (BinaryAffineCoordinateChart IsBinaryAffineSupport
  IsCFGWBinaryAffine BinaryAffineSupport binaryWordBits binaryXor binaryXorShiftSignature
  binaryXor_zero_left binaryXor_right_self binaryXor_cancel_right)

/-- The source boundary with a unary cap at the selected slot. -/
def caiFuActualSelectedUnaryCap
    {K : Type} [Field K] {palette : Palette K 2}
    (n : ℕ) (slot : Fin (n + 2))
    (source : PaletteFormalBoundary palette (fun _ : Fin (n + 2) => false))
    (probe : PaletteFormalBoundary palette (fun _ : Fin 1 => true)) :
    PaletteFormalBoundary palette (fun _ : Fin (n + 1) => false) :=
  let cut := (n + 2) - slot.val
  let rotated := (source.rotateN cut).relabelColour (caiFuAllNegative_rotateWord cut (n + 2))
  caiFuActualFreeUnaryCapAfterRotation palette n (n + 1) rotated probe

/-- Capping a slot by a probe unary gives a scaled weighted sum of the two fibres of the source. -/
theorem caiFuActualSelectedUnaryCap_weightedValue
    (P : Presentation 2) (n : ℕ) (slot : Fin (n + 2))
    (source : PaletteFormalBoundary P.palette (fun _ : Fin (n + 2) => false))
    (probe : PaletteFormalBoundary P.palette (fun _ : Fin 1 => true))
    (weight scale : P.K)
    (probeRead : ∀ bit : Fin 2, probe.sourceValue ![bit] =
      scale * (if bit = 0 then 1 else weight))
    (tail : Fin (n + 1) → Fin 2) :
    (caiFuActualSelectedUnaryCap n slot source probe).sourceValue tail =
      scale * (source.sourceValue (caiFuSelectedRightFibreWord (n + 1) slot 0 tail) +
        weight * source.sourceValue (caiFuSelectedRightFibreWord (n + 1) slot 1 tail)) := by
  rw [caiFuActualSelectedUnaryCap,
    caiFuActualFreeUnaryCapAfterRotation_weightedValue P _ _ _ probe weight scale probeRead]
  dsimp only
  rw [cai_fu_rotate_last_bit_to_first, cai_fu_rotate_last_bit_to_first]
  simp only [PaletteFormalBoundary.sourceValue_relabelColour, PaletteFormalBoundary.sourceValue_rotateN]
  rfl

/-- Capping a slot by a pin gives the scaled fibre of the source at the pinned bit. -/
theorem caiFuActualSelectedUnaryCap_deltaValue
    (P : Presentation 2) (n : ℕ) (slot : Fin (n + 2))
    (source : PaletteFormalBoundary P.palette (fun _ : Fin (n + 2) => false))
    (pin : PaletteFormalBoundary P.palette (fun _ : Fin 1 => true))
    (bit : Fin 2) (scale : P.K)
    (pinRead : ∀ state : Fin 2, pin.sourceValue ![state] = if state = bit then scale else 0)
    (tail : Fin (n + 1) → Fin 2) :
    (caiFuActualSelectedUnaryCap n slot source pin).sourceValue tail =
      source.sourceValue (caiFuSelectedRightFibreWord (n + 1) slot bit tail) * scale := by
  rw [caiFuActualSelectedUnaryCap,
    caiFuActualFreeUnaryCapAfterRotation_delta P.palette n (n + 1) _ pin bit scale pinRead,
    cai_fu_rotate_last_bit_to_first, PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotateN]
  rfl

/-- If capping a slot of the source by a nonzero pin at `bit` gives an affine boundary, then the
    fibre of the source at that slot and bit is affine. -/
theorem caiFuActualSelectedUnaryCap_delta_affine_reflect
    (P : Presentation 2) (n : ℕ) (slot : Fin (n + 2))
    (source : PaletteFormalBoundary P.palette (fun _ : Fin (n + 2) => false))
    (pin : PaletteFormalBoundary P.palette (fun _ : Fin 1 => true))
    (bit : Fin 2) (scale : P.K) (scaleNe : scale ≠ 0)
    (pinRead : ∀ state : Fin 2, pin.sourceValue ![state] = if state = bit then scale else 0)
    (affine : IsCFGWBinaryAffine Complex.I
      (caiFuComplexBoundarySignature P (caiFuActualSelectedUnaryCap n slot source pin))) :
    IsCFGWBinaryAffine Complex.I (caiFuSelectedFibreSignature P n source slot bit) := by
  let child := caiFuActualSelectedUnaryCap n slot source pin
  let embed := presentationComplexEmbedding P
  have table :
      (⟨n + 1, fun word => embed (child.sourceValue word) / embed scale⟩ :
        SymPlGH.Statement.Signature ℂ 2) = caiFuSelectedFibreSignature P n source slot bit := by
    apply congrArg (fun entries => (⟨n + 1, entries⟩ : SymPlGH.Statement.Signature ℂ 2))
    funext tail
    change embed (child.sourceValue tail) / embed scale =
      embed (source.sourceValue (caiFuSelectedRightFibreWord (n + 1) slot bit tail))
    rw [caiFuActualSelectedUnaryCap_deltaValue P n slot source pin bit scale pinRead, map_mul,
      mul_div_cancel_right₀ _ ((map_ne_zero embed).mpr scaleNe)]
  exact table ▸ affine.divide Complex.I (caiFuComplexBoundarySignature P child) (embed scale)

/-- If a source with affine support has at most one nonzero fibre value at the slot and its cap by
    a fourth-root probe is affine, then the source is affine. -/
theorem caiFuActualSelectedUnaryCap_affine_reflect
    (P : Presentation 2) (n : ℕ) (slot : Fin (n + 2))
    (source : PaletteFormalBoundary P.palette (fun _ : Fin (n + 2) => false))
    (probe : PaletteFormalBoundary P.palette (fun _ : Fin 1 => true))
    (weight scale : P.K) (root : weight ^ 4 = 1) (scaleNe : scale ≠ 0)
    (probeRead : ∀ bit : Fin 2, probe.sourceValue ![bit] =
      scale * (if bit = 0 then 1 else weight))
    (support : IsBinaryAffineSupport (caiFuComplexBoundarySignature P source))
    (unique : ∀ tail, source.sourceValue (caiFuSelectedRightFibreWord (n + 1) slot 0 tail) = 0 ∨
      source.sourceValue (caiFuSelectedRightFibreWord (n + 1) slot 1 tail) = 0)
    (affine : IsCFGWBinaryAffine Complex.I
      (caiFuComplexBoundarySignature P (caiFuActualSelectedUnaryCap n slot source probe))) :
    IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source) := by
  classical
  let emb := presentationComplexEmbedding P
  let cap := caiFuActualSelectedUnaryCap n slot source probe
  let ports (j : Fin (n + 1)) := ((finRotate (n + 2))^[slot.val]) j.succ
  have weightRoot : emb weight ^ 4 = 1 := by rw [← map_pow, root, map_one]
  have scaleLive : emb scale ≠ 0 := (map_ne_zero emb).mpr scaleNe
  obtain ⟨phase, phaseRead⟩ := exists_fourthPhase_of_pow_four_eq_one Complex.I Complex.I_sq _ weightRoot
  let correction : CaiFuAffinePolynomial (n + 2) :=
    ⟨0, Pi.single slot (-phase), fun _ _ => 0⟩
  let inverse := affinePolynomialTerms correction
  have inversePhase (word : Fin (n + 2) → Fin 2) :
      emb (if word slot = 0 then 1 else weight) *
        fourthPhase Complex.I (affineCoefficientRawExponent inverse (binaryWordBits word)) = 1 := by
    have exponent : affineCoefficientRawExponent inverse (binaryWordBits word) =
        (-phase) * z4OfF2 (binaryWordBits word slot) := by
      rw [affinePolynomialTerms_rawExponent]
      simp [correction, CaiFuAffinePolynomial.rawExponent, Pi.single_apply]
    rw [exponent]
    have bit : word slot = 0 ∨ word slot = 1 := by omega
    rcases bit with zero | one
    · simp [zero, binaryWordBits]
    · have notZero : word slot ≠ 0 := by simp [one]
      rw [ite_eq_right notZero, phaseRead, show binaryWordBits word slot = 1 by simp [binaryWordBits, one]]
      rw [show z4OfF2 1 = 1 by decide, mul_one, ← fourthPhase_add _ Complex.I_sq,
        add_neg_cancel, fourthPhase_zero]
  obtain ⟨rows, sourceSupport⟩ := support
  obtain ⟨scalar, childRows, childTerms, childRead⟩ := affine
  change List (AffineParityCoefficientTerm (n + 1)) at childTerms
  refine ⟨scalar / emb scale, rows, affineParityTermsOnPorts ports childTerms ++ inverse, ?_⟩
  intro word
  change Fin (n + 2) → Fin 2 at word
  by_cases live : source.sourceValue word ≠ 0
  · let bit := word slot
    let fibre := caiFuSelectedRightFibreEquiv (n + 1) slot bit
    let marked := (⟨word, rfl⟩ : {word : Fin (n + 2) → Fin 2 // word slot = bit})
    let tail := fibre.symm marked
    have restore : caiFuSelectedRightFibreWord (n + 1) slot bit tail = word :=
      congrArg Subtype.val (fibre.apply_symm_apply marked)
    have readTail : binaryWordBits tail = binaryWordBits word ∘ ports :=
      caiFuSelectedRightFibreEquiv_inverse_bits n slot bit marked
    have capRead : cap.sourceValue tail = scale *
        ((if bit = 0 then 1 else weight) * source.sourceValue word) := by
      rw [caiFuActualSelectedUnaryCap_weightedValue P n slot source probe weight scale probeRead]
      have bitCases : bit = 0 ∨ bit = 1 := by omega
      rcases bitCases with zero | one
      · have atZero : caiFuSelectedRightFibreWord (n + 1) slot 0 tail = word := by simpa [zero] using restore
        have atOne := (unique tail).resolve_left (atZero.symm ▸ live)
        rw [atZero, atOne, mul_zero, add_zero, ite_eq_left zero, one_mul]
      · have atOne : caiFuSelectedRightFibreWord (n + 1) slot 1 tail = word := by simpa [one] using restore
        have atZero := (unique tail).resolve_right (atOne.symm ▸ live)
        have notZero : bit ≠ 0 := by simp [one]
        rw [atZero, atOne, zero_add, ite_eq_right notZero]
    have capEmbedded : emb (cap.sourceValue tail) ≠ 0 := by
      rw [capRead, map_mul, map_mul]
      refine mul_ne_zero scaleLive (mul_ne_zero ?_ ((map_ne_zero emb).mpr live))
      intro h
      exact one_ne_zero (by rw [← inversePhase word]; simp [bit, h])
    have childValue := childRead tail
    change emb (cap.sourceValue tail) =
      if BinaryAffineSupport childRows tail then
        scalar * fourthPhase Complex.I (affineCoefficientRawExponent childTerms (binaryWordBits tail))
      else 0 at childValue
    have childInside : BinaryAffineSupport childRows tail := by
      by_contra outside
      exact capEmbedded (by rw [childValue, ite_eq_right outside])
    rw [ite_eq_left childInside] at childValue
    have parentInside := (sourceSupport word).mp ((map_ne_zero emb).mpr live)
    change emb (source.sourceValue word) =
      if BinaryAffineSupport rows word then
        scalar / emb scale * fourthPhase Complex.I
          (affineCoefficientRawExponent (affineParityTermsOnPorts ports childTerms ++ inverse) (binaryWordBits word))
      else 0
    rw [ite_eq_left parentInside, affineCoefficientRawExponent_append, affineParityTermsOnPorts_rawExponent,
      ← readTail, fourthPhase_add _ Complex.I_sq]
    calc
      _ = emb (cap.sourceValue tail) / emb scale *
          fourthPhase Complex.I (affineCoefficientRawExponent inverse (binaryWordBits word)) := by
        rw [capRead, map_mul, map_mul, mul_comm (emb scale), mul_div_cancel_right₀ _ scaleLive]
        change _ = emb (if word slot = 0 then 1 else weight) * emb (source.sourceValue word) *
          fourthPhase Complex.I (affineCoefficientRawExponent inverse (binaryWordBits word))
        rw [mul_comm (emb (if word slot = 0 then 1 else weight)), mul_assoc, inversePhase word, mul_one]
      _ = _ := by rw [childValue]; ring
  · have parentOutside : ¬ BinaryAffineSupport rows word :=
      fun inside => live ((map_ne_zero emb).mp ((sourceSupport word).mpr inside))
    change emb (source.sourceValue word) = if BinaryAffineSupport rows word then _ else 0
    rw [ite_eq_right parentOutside, not_ne_iff.mp live, map_zero]

/-- Two fibre words with a common tail agree away from the selected port. -/
theorem caiFuSelectedRightFibreWord_eq_of_other_port
    (n : ℕ) (slot port : Fin (n + 2)) (other : port ≠ slot)
    (tail : Fin (n + 1) → Fin 2) (first second : Fin 2) :
    caiFuSelectedRightFibreWord (n + 1) slot first tail port =
      caiFuSelectedRightFibreWord (n + 1) slot second tail port := by
  have instanceNZ : NeZero (n + 2) := ⟨by omega⟩
  let step := Fin.ofNat (n + 2) ((n + 2) - slot.val)
  have selected : slot + step = 0 := by
    apply Fin.ext
    simp only [step, Fin.val_add, Fin.val_zero, Fin.val_ofNat]
    by_cases atZero : slot.val = 0
    · simp [atZero]
    · rw [Nat.mod_eq_of_lt (by omega : (n + 2) - slot.val < n + 2),
        show slot.val + ((n + 2) - slot.val) = n + 2 by omega, Nat.mod_self]
  have surviving : port + step ≠ 0 := fun h => other (add_right_cancel (h.trans selected.symm))
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero surviving
  simp only [caiFuSelectedRightFibreWord, rotateAssignmentN_apply]
  change (Fin.cons first tail : Fin (n + 2) → Fin 2) (port + step) =
    (Fin.cons second tail : Fin (n + 2) → Fin 2) (port + step)
  rw [← hj, Fin.cons_succ, Fin.cons_succ]

/-- A proper nonempty affine coset has a dependent port. Translate
only the support for finding that port and cap the original table. -/
theorem caiFuActualSelectedUnaryCap_exists_nonaffine_of_properAffineSupport
    (P : Presentation 2) (n : ℕ)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin (n + 2) => false))
    (probe : PaletteFormalBoundary P.palette (fun _ : Fin 1 => true))
    (weight scale : P.K) (root : weight ^ 4 = 1) (scaleNe : scale ≠ 0)
    (probeRead : ∀ bit : Fin 2, probe.sourceValue ![bit] =
      scale * (if bit = 0 then 1 else weight))
    (support : IsBinaryAffineSupport (caiFuComplexBoundarySignature P source))
    (present : ∃ word, source.sourceValue word ≠ 0)
    (missing : ∃ word, source.sourceValue word = 0)
    (outside : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source)) :
    ∃ slot : Fin (n + 2), ¬ IsCFGWBinaryAffine Complex.I
      (caiFuComplexBoundarySignature P (caiFuActualSelectedUnaryCap n slot source probe)) := by
  classical
  obtain ⟨anchor, anchorNe⟩ := present
  obtain ⟨absent, absentEq⟩ := missing
  let f := caiFuComplexBoundarySignature P source
  let shifted := binaryXorShiftSignature f anchor
  let embed := presentationComplexEmbedding P
  have vacuum : shifted.table (fun _ => 0) ≠ 0 := by
    change embed (source.sourceValue (binaryXor (fun _ => 0) anchor)) ≠ 0
    rw [binaryXor_zero_left]
    exact (map_ne_zero embed).mpr anchorNe
  have shiftedRead (word : Fin (n + 2) → Fin 2) :
      shifted.table (binaryXor word anchor) = embed (source.sourceValue word) := by
    change embed (source.sourceValue (binaryXor (binaryXor word anchor) anchor)) = _
    rw [binaryXor_right_self]
  obtain ⟨chart⟩ := (support.xorShift f anchor).exists_coordinateChart shifted vacuum
  have omitted : ∃ slot : Fin (n + 2), ∀ i, chart.ports i ≠ slot := by
    by_contra! all
    let word := binaryXor absent anchor
    let coordinate := binaryWordBits (word ∘ chart.ports)
    have same : chart.lift coordinate = binaryWordBits word := by
      funext port
      obtain ⟨i, rfl⟩ := all port
      rw [chart.selected]
      rfl
    have live := (chart.support_iff word).mpr ⟨coordinate, same⟩
    exact live ((shiftedRead absent).trans (by rw [absentEq, map_zero]))
  obtain ⟨slot, omitted⟩ := omitted
  refine ⟨slot, fun affine => outside
    (caiFuActualSelectedUnaryCap_affine_reflect P n slot source probe weight scale root scaleNe
      probeRead support ?_ affine)⟩
  intro tail
  by_contra! live
  let first := caiFuSelectedRightFibreWord (n + 1) slot 0 tail
  let second := caiFuSelectedRightFibreWord (n + 1) slot 1 tail
  let a := binaryXor first anchor
  let b := binaryXor second anchor
  have aLive : shifted.table a ≠ 0 := (shiftedRead first).symm ▸ (map_ne_zero embed).mpr live.1
  have bLive : shifted.table b ≠ 0 := (shiftedRead second).symm ▸ (map_ne_zero embed).mpr live.2
  have samePorts : a ∘ chart.ports = b ∘ chart.ports := by
    funext port
    change first (chart.ports port) + anchor (chart.ports port) =
      second (chart.ports port) + anchor (chart.ports port)
    exact congrArg (· + anchor (chart.ports port))
      (caiFuSelectedRightFibreWord_eq_of_other_port n slot _ (omitted port) tail 0 1)
  have sameWord := congrArg (fun selected => chart.word (binaryWordBits selected)) samePorts
  have same : a = b := (chart.word_of_nonzero a aLive).symm.trans
    (sameWord.trans (chart.word_of_nonzero b bLive))
  have equal : first = second := (binaryXor_cancel_right first second anchor).mp same
  have equalBit := congrFun equal slot
  change caiFuSelectedRightFibreWord (n + 1) slot 0 tail slot =
    caiFuSelectedRightFibreWord (n + 1) slot 1 tail slot at equalBit
  rw [caiFuSelectedRightFibreWord_slot, caiFuSelectedRightFibreWord_slot] at equalBit
  exact (by decide : (0 : Fin 2) ≠ 1) equalBit

end SymPlGH.Bridge
