module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualFreePinCap

/-!
# Two extreme values from one actual zero pin

Pin the zero coordinates of a chosen right-table word using an
actual scaled left zero pin. The resulting planar right boundary
retains the vacuum and chosen-word values with the same nonzero
product of pin scales. This is the first case of Cai–Fu Lemma 3.9.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F]

private theorem caiFuFreeZeroAppend_rotate
    (k steps : ℕ) :
    rotateAssignmentN (domainCardinality := 2) steps
      (Fin.append (m := k + 1) (n := 1)
        (fun _ => (0 : Fin 2)) ![(0 : Fin 2)]) =
      (fun _ => (0 : Fin 2)) := by
  have hword : Fin.append (m := k + 1) (n := 1)
      (fun _ => (0 : Fin 2)) ![(0 : Fin 2)] =
      (fun _ : Fin (k + 2) => (0 : Fin 2)) := by
    funext port
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) port <;>
      simp
  rw [hword, rotateAssignmentN_eq_iterate]
  rfl

/-- The exact physical zero-coordinate face from a scaled actual
pin. One scale multiplies both relevant endpoint coefficients. -/
theorem caiFuActualFree_zeroPinFace
    (palette : Palette F 2)
    (zero_pin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true))
    (zeroScalar : F) (hzeroScalar : zeroScalar ≠ 0)
    (hzeroPin : ∀ state : Fin 2,
      zero_pin.sourceValue ![state] =
        if state = 0 then zeroScalar else 0)
    (arity : ℕ)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin arity => false))
    (point : Fin arity → Fin 2)
    (positive : 0 < booleanHammingWeight point) :
    ∃ (residual : PaletteFormalBoundary palette
        (fun _ : Fin (booleanHammingWeight point) => false))
      (scale : F),
      scale ≠ 0 ∧
      residual.sourceValue (fun _ => 0) =
        right.sourceValue (fun _ => 0) * scale ∧
      residual.sourceValue (fun _ => 1) =
        right.sourceValue point * scale := by
  suffices witness : ∃ (width : ℕ)
      (residual : PaletteFormalBoundary palette
        (fun _ : Fin width => false)) (scale : F),
        width = booleanHammingWeight point ∧
        scale ≠ 0 ∧
        residual.sourceValue (fun _ => 0) =
          right.sourceValue (fun _ => 0) * scale ∧
        residual.sourceValue (fun _ => 1) =
          right.sourceValue point * scale by
    obtain ⟨width, residual, scale, hwidth,
      hscale, hzero, hone⟩ := witness
    subst width
    exact ⟨residual, scale, hscale, hzero, hone⟩
  induction arity using Nat.strong_induction_on with
  | ind arity ih =>
    by_cases hallOne : point = fun _ => 1
    · have hweight : booleanHammingWeight point = arity := by
        rw [hallOne]
        simp [booleanHammingWeight]
      refine ⟨arity, right, 1, hweight.symm,
        one_ne_zero, ?_, ?_⟩
      · simp
      · simpa using congrArg right.sourceValue hallOne.symm
    · have hlt := booleanHammingWeight_lt_arity_of_ne_ones
        point hallOne
      cases arity with
      | zero => omega
      | succ arity =>
        cases arity with
        | zero => omega
        | succ k =>
          have hsomeZero : ∃ port : Fin (k + 2),
              point port = 0 := by
            by_contra hnone
            apply hallOne
            funext port
            exact Fin.eq_one_of_ne_zero (point port)
              (fun h => hnone ⟨port, h⟩)
          obtain ⟨port, hzero⟩ := hsomeZero
          obtain ⟨rest, hrestore⟩ :=
            caiFuSelectedZero_preimage k port point hzero
          let steps := k + 1 - port.val
          let next := caiFuActualFreeUnaryCapAfterRotation
            palette k steps right zero_pin
          have hweight : booleanHammingWeight rest =
              booleanHammingWeight point := by
            have h := booleanHammingWeight_rotateAssignmentN
              steps (Fin.append (m := k + 1) (n := 1)
                rest ![(0 : Fin 2)])
            rw [hrestore, booleanHammingWeight_append_zero] at h
            exact h.symm
          have hzeroValue : next.sourceValue (fun _ => 0) =
              right.sourceValue (fun _ => 0) * zeroScalar := by
            rw [show next =
              caiFuActualFreeUnaryCapAfterRotation
                palette k steps right zero_pin from rfl,
              caiFuActualFreeUnaryCapAfterRotation_delta
                palette k steps right zero_pin 0 zeroScalar
                hzeroPin,
              caiFuFreeZeroAppend_rotate]
          have hpointValue : next.sourceValue rest =
              right.sourceValue point * zeroScalar := by
            rw [show next =
              caiFuActualFreeUnaryCapAfterRotation
                palette k steps right zero_pin from rfl,
              caiFuActualFreeUnaryCapAfterRotation_delta
                palette k steps right zero_pin 0 zeroScalar
                hzeroPin, hrestore]
          obtain ⟨width, residual, scale, hdimension,
            hscale, hfirst, hlast⟩ :=
            ih (k + 1) (by omega) next rest (by omega)
          refine ⟨width, residual, zeroScalar * scale,
            hdimension.trans hweight,
            mul_ne_zero hzeroScalar hscale, ?_, ?_⟩
          · calc
              residual.sourceValue (fun _ => 0) =
                  next.sourceValue (fun _ => 0) * scale := hfirst
              _ = right.sourceValue (fun _ => 0) *
                  (zeroScalar * scale) := by rw [hzeroValue]; ring
          · calc
              residual.sourceValue (fun _ => 1) =
                  next.sourceValue rest * scale := hlast
              _ = right.sourceValue point *
                  (zeroScalar * scale) := by rw [hpointValue]; ring

end SymPlGH.Bridge
