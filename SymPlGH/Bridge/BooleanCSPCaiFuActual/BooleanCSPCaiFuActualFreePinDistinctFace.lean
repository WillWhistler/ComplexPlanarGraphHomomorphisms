module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualFreePinCap
public import SymPlGH.Core.CaiFuMinimalDistinctValueFace

/-!
# Physical minimum-distance distinct-value face from actual pins

A left zero pin and an actual scaled left one pin cap the common
coordinates of a minimum-distance pair of different nonzero values.
At each step the two values receive the same nonzero scalar. The
remaining right boundary is planar and its only nonzero words are
the two complementary endpoints.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F]

/-- One selected common-coordinate cap preserves a closest
distinct-value pair, including the exact nonzero scaling shared by
both entries. -/
theorem caiFuActualFreeFixedCap_minimalDistinctPair_step
    (palette : Palette F 2) (k : ℕ)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => false))
    (zero_pin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true))
    (onePin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true))
    (zeroScalar oneScalar : F)
    (hzeroScalar : zeroScalar ≠ 0)
    (honeScalar : oneScalar ≠ 0)
    (hzeroPin : ∀ state : Fin 2,
      zero_pin.sourceValue ![state] =
        if state = 0 then zeroScalar else 0)
    (honePin : ∀ state : Fin 2,
      onePin.sourceValue ![state] =
        if state = 1 then oneScalar else 0)
    (first second : Fin (k + 2) → Fin 2)
    (hfirst : right.sourceValue first ≠ 0)
    (hsecond : right.sourceValue second ≠ 0)
    (hdiff : right.sourceValue first ≠ right.sourceValue second)
    (hminimal : ∀ u v, right.sourceValue u ≠ 0 →
      right.sourceValue v ≠ 0 →
      right.sourceValue u ≠ right.sourceValue v →
        booleanHammingDistance first second ≤
          booleanHammingDistance u v)
    (port : Fin (k + 2))
    (hcommon : first port = second port) :
    let colour := first port
    let capped := caiFuActualFreeFixedCapAfterRotation palette k
      (k + 1 - port.val) right zero_pin onePin colour
    ∃ first' second' : Fin (k + 1) → Fin 2,
      capped.sourceValue first' ≠ 0 ∧
      capped.sourceValue second' ≠ 0 ∧
      capped.sourceValue first' ≠ capped.sourceValue second' ∧
      (∀ u v, capped.sourceValue u ≠ 0 →
        capped.sourceValue v ≠ 0 →
        capped.sourceValue u ≠ capped.sourceValue v →
          booleanHammingDistance first' second' ≤
            booleanHammingDistance u v) := by
  let colour := first port
  let steps := k + 1 - port.val
  let capped := caiFuActualFreeFixedCapAfterRotation palette k
    steps right zero_pin onePin colour
  obtain ⟨first', hrestoreFirst⟩ :=
    caiFuSelectedFixed_preimage k port colour first rfl
  obtain ⟨second', hrestoreSecond⟩ :=
    caiFuSelectedFixed_preimage k port colour second hcommon.symm
  have hdistance : booleanHammingDistance first' second' =
      booleanHammingDistance first second := by
    have h := caiFuSelectedFixed_distance k steps colour first' second'
    rw [hrestoreFirst, hrestoreSecond] at h
    exact h.symm
  let factor : F := if colour = 0 then zeroScalar else oneScalar
  have hfactor : factor ≠ 0 := by
    by_cases hcolour : colour = 0
    · simpa [factor, hcolour] using hzeroScalar
    · simpa [factor, hcolour] using honeScalar
  have hvalue (bits : Fin (k + 1) → Fin 2) :
      capped.sourceValue bits =
        right.sourceValue
          (rotateAssignmentN steps
            (Fin.append (m := k + 1) (n := 1)
              bits ![colour])) * factor :=
    caiFuActualFreeFixedCapAfterRotation_value palette k steps
      right zero_pin onePin zeroScalar oneScalar hzeroPin honePin colour bits
  have hfirstValue : capped.sourceValue first' =
      right.sourceValue first * factor := by
    rw [hvalue, hrestoreFirst]
  have hsecondValue : capped.sourceValue second' =
      right.sourceValue second * factor := by
    rw [hvalue, hrestoreSecond]
  have hsupport (bits : Fin (k + 1) → Fin 2) :
      capped.sourceValue bits ≠ 0 ↔
        right.sourceValue
          (rotateAssignmentN steps
            (Fin.append (m := k + 1) (n := 1)
              bits ![colour])) ≠ 0 :=
    caiFuActualFreeFixedCapAfterRotation_support_iff palette k steps
      right zero_pin onePin zeroScalar oneScalar hzeroScalar honeScalar hzeroPin honePin colour bits
  refine ⟨first', second', ?_, ?_, ?_, ?_⟩
  · rw [hfirstValue]
    exact mul_ne_zero hfirst hfactor
  · rw [hsecondValue]
    exact mul_ne_zero hsecond hfactor
  · rw [hfirstValue, hsecondValue]
    intro h
    exact hdiff (mul_right_cancel₀ hfactor h)
  · intro u v hu hv huv
    have hsourceU := (hsupport u).mp hu
    have hsourceV := (hsupport v).mp hv
    have hsourceDiff :
        right.sourceValue
            (rotateAssignmentN steps
              (Fin.append (m := k + 1) (n := 1)
                u ![colour])) ≠
          right.sourceValue
            (rotateAssignmentN steps
              (Fin.append (m := k + 1) (n := 1)
                v ![colour])) := by
      intro heq
      apply huv
      rw [hvalue u, hvalue v, heq]
    have hle := hminimal _ _ hsourceU hsourceV hsourceDiff
    rw [← hdistance, caiFuSelectedFixed_distance] at hle
    exact hle

/-- Repeated selected caps produce an actual right boundary with
exactly two nonzero support words of different value. Their ordered
port positions remain those inherited from the physical rotations. -/
theorem caiFuActualFree_minimalDistinctPair_twoPointFace
    (palette : Palette F 2)
    (zero_pin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true))
    (onePin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true))
    (zeroScalar oneScalar : F)
    (hzeroScalar : zeroScalar ≠ 0)
    (honeScalar : oneScalar ≠ 0)
    (hzeroPin : ∀ state : Fin 2,
      zero_pin.sourceValue ![state] =
        if state = 0 then zeroScalar else 0)
    (honePin : ∀ state : Fin 2,
      onePin.sourceValue ![state] =
        if state = 1 then oneScalar else 0) :
    ∀ (arity : ℕ)
      (right : PaletteFormalBoundary palette
        (fun _ : Fin arity => false))
      (first second : Fin arity → Fin 2),
      right.sourceValue first ≠ 0 →
      right.sourceValue second ≠ 0 →
      right.sourceValue first ≠ right.sourceValue second →
      (∀ u v, right.sourceValue u ≠ 0 →
        right.sourceValue v ≠ 0 →
        right.sourceValue u ≠ right.sourceValue v →
          booleanHammingDistance first second ≤
            booleanHammingDistance u v) →
      ∃ (residualArity : ℕ)
        (residual : PaletteFormalBoundary palette
          (fun _ : Fin residualArity => false))
        (first' second' : Fin residualArity → Fin 2),
        residualArity ≤ arity ∧
        residual.sourceValue first' ≠ 0 ∧
        residual.sourceValue second' ≠ 0 ∧
        residual.sourceValue first' ≠ residual.sourceValue second' ∧
        (∀ port : Fin residualArity,
          first' port ≠ second' port) ∧
        (∀ bits, residual.sourceValue bits ≠ 0 →
          bits = first' ∨ bits = second') := by
  intro arity
  induction arity using Nat.strong_induction_on with
  | ind arity ih =>
      intro right first second hfirst hsecond hdiff hminimal
      by_cases hfull : ∀ port : Fin arity,
          first port ≠ second port
      · refine ⟨arity, right, first, second,
          le_refl _, hfirst, hsecond, hdiff, hfull, ?_⟩
        intro bits hbits
        by_cases hfirstBits : bits = first
        · exact Or.inl hfirstBits
        by_cases hsecondBits : bits = second
        · exact Or.inr hsecondBits
        have hzero := minimal_distinctNonzeroValue_face_support
          right.sourceValue first second hfirst hsecond
          hdiff hminimal bits
          (by
            intro port hcommon
            exact False.elim (hfull port hcommon))
          hfirstBits hsecondBits
        exact False.elim (hbits hzero)
      · have hport : ∃ port : Fin arity,
            first port = second port := by
          by_contra hnone
          apply hfull
          intro port hcommon
          exact hnone ⟨port, hcommon⟩
        obtain ⟨port, hcommon⟩ := hport
        cases arity with
        | zero => exact port.elim0
        | succ arity =>
          cases arity with
          | zero =>
              have heq : first = second := by
                funext index
                have hindex : index = port := by
                  apply Fin.ext
                  have hi := index.isLt
                  have hp := port.isLt
                  omega
                simpa only [hindex] using hcommon
              exact False.elim (hdiff (congrArg right.sourceValue heq))
          | succ k =>
              let colour := first port
              let capped := caiFuActualFreeFixedCapAfterRotation
                palette k (k + 1 - port.val)
                  right zero_pin onePin colour
              obtain ⟨first', second', hfirst', hsecond',
                hdiff', hminimal'⟩ :=
                caiFuActualFreeFixedCap_minimalDistinctPair_step
                  palette k right zero_pin onePin zeroScalar oneScalar
                  hzeroScalar honeScalar hzeroPin honePin first second hfirst hsecond hdiff hminimal
                  port hcommon
              obtain ⟨residualArity, residual, finalFirst,
                finalSecond, hbound, hfinalFirst, hfinalSecond,
                hfinalDiff, hfinalFull, hfinalSupport⟩ :=
                ih (k + 1) (by omega) capped first' second'
                  hfirst' hsecond' hdiff' hminimal'
              exact ⟨residualArity, residual, finalFirst,
                finalSecond, by omega, hfinalFirst, hfinalSecond,
                hfinalDiff, hfinalFull, hfinalSupport⟩

end SymPlGH.Bridge
