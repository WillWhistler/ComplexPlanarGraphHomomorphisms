module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualDistinctValueTrace

/-!
# Selected planar caps from actual left pins

The CSP basis has named left EQ₁ and EQ₂ rows, while its zero/one
pins can be actual gadgets built from an adjoined right pin. This
module lets the selected-port cap consume those actual boundaries,
with separate nonzero scales for the two colours.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F]

/-- The exact local contraction with an arbitrary actual left
unary boundary. -/
theorem caiFuRightFanActualUnaryCap_value
    (palette : Palette F 2) (k : ℕ)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => false))
    (pin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true))
    (bits : Fin (k + 1) → Fin 2) :
    (rightFanPinLast palette k right pin).sourceValue bits =
      ∑ state : Fin 2,
        right.sourceValue
          (Fin.append (m := k + 1) (n := 1)
            bits ![state]) * pin.sourceValue ![state] := by
  rw [rightFanPinLast_sourceValue]
  unfold diagonalFinalPair
  apply Finset.sum_congr rfl
  intro state _
  rw [PaletteFormalBoundary.sourceValue_juxtapose]
  change right.sourceValue
      ((Fin.append (m := k + 1) (n := 2)
        bits ![state, state]) ∘ Fin.castAdd 1) *
      pin.sourceValue
        ((Fin.append (m := k + 1) (n := 2)
          bits ![state, state]) ∘ Fin.natAdd (k + 2)) = _
  have hprefix :
      (Fin.append (m := k + 1) (n := 2)
        bits ![state, state]) ∘ Fin.castAdd 1 =
          Fin.append (m := k + 1) (n := 1)
            bits ![state] := by
    have hdouble : (![state, state] : Fin 2 → Fin 2) =
        Fin.snoc ![state] state := by
      funext index
      fin_cases index <;> simp
    rw [hdouble, Fin.append_snoc]
    exact Fin.snoc_comp_castSucc
  have hsuffix :
      (Fin.append (m := k + 1) (n := 2)
        bits ![state, state]) ∘ Fin.natAdd (k + 2) =
          ![state] := by
    have hdouble : (![state, state] : Fin 2 → Fin 2) =
        Fin.snoc ![state] state := by
      funext index
      fin_cases index <;> simp
    rw [hdouble, Fin.append_snoc]
    funext index
    have hlast : Fin.natAdd (k + 2) index =
        Fin.last (k + 2) := by
      apply Fin.ext
      have hindex := index.isLt
      simp only [Fin.natAdd, Fin.last]
      omega
    simp only [Function.comp_apply]
    rw [hlast, Fin.snoc_last]
    fin_cases index
    rfl
  rw [hprefix, hsuffix]

/-- A selected clockwise cut followed by one actual unary cap. -/
def caiFuActualFreeUnaryCapAfterRotation
    (palette : Palette F 2) (k steps : ℕ)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => false))
    (pin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true)) :
    PaletteFormalBoundary palette
      (fun _ : Fin (k + 1) => false) :=
  rightFanPinLast palette k
    ((right.rotateN steps).relabelColour
      (caiFuAllNegative_rotateWord steps (k + 2))) pin

/-- After rotation and capping the last port with a free unary pin, the value at `bits` is the sum
    over the capped state of the rotated right boundary value times the pin value. -/
theorem caiFuActualFreeUnaryCapAfterRotation_value
    (palette : Palette F 2) (k steps : ℕ)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => false))
    (pin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true))
    (bits : Fin (k + 1) → Fin 2) :
    (caiFuActualFreeUnaryCapAfterRotation palette k steps
      right pin).sourceValue bits =
      ∑ state : Fin 2,
        right.sourceValue
          (rotateAssignmentN steps
            (Fin.append (m := k + 1) (n := 1)
              bits ![state])) *
          pin.sourceValue ![state] := by
  rw [caiFuActualFreeUnaryCapAfterRotation,
    caiFuRightFanActualUnaryCap_value]
  apply Finset.sum_congr rfl
  intro state _
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotateN]

/-- One actual scaled delta pin substitutes its bit at the
selected final port. -/
theorem caiFuActualFreeUnaryCapAfterRotation_delta
    (palette : Palette F 2) (k steps : ℕ)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => false))
    (pin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true))
    (colour : Fin 2) (scalar : F)
    (hpin : ∀ state : Fin 2,
      pin.sourceValue ![state] =
        if state = colour then scalar else 0)
    (bits : Fin (k + 1) → Fin 2) :
    (caiFuActualFreeUnaryCapAfterRotation palette k steps
      right pin).sourceValue bits =
      right.sourceValue
        (rotateAssignmentN steps
          (Fin.append (m := k + 1) (n := 1)
            bits ![colour])) * scalar := by
  rw [caiFuActualFreeUnaryCapAfterRotation_value]
  fin_cases colour <;>
    simp [hpin]

/-- Select the actual zero or one pin at one common coordinate.
Both resources may be compound planar boundaries rather than named
left rows. -/
def caiFuActualFreeFixedCapAfterRotation
    (palette : Palette F 2) (k steps : ℕ)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => false))
    (zero_pin onePin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true))
    (colour : Fin 2) :
    PaletteFormalBoundary palette
      (fun _ : Fin (k + 1) => false) :=
  if colour = 0 then
    caiFuActualFreeUnaryCapAfterRotation palette k steps
      right zero_pin
  else
    caiFuActualFreeUnaryCapAfterRotation palette k steps
      right onePin

/-- Rotating a right boundary by `steps` and capping its last port with the zero or one pin of
    colour `c` gives the boundary whose value at `bits` is the rotated source value at `bits`
    followed by `c`, times the pin's scalar. -/
theorem caiFuActualFreeFixedCapAfterRotation_value
    (palette : Palette F 2) (k steps : ℕ)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => false))
    (zero_pin onePin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true))
    (zeroScalar oneScalar : F)
    (hzero : ∀ state : Fin 2,
      zero_pin.sourceValue ![state] =
        if state = 0 then zeroScalar else 0)
    (hone : ∀ state : Fin 2,
      onePin.sourceValue ![state] =
        if state = 1 then oneScalar else 0)
    (colour : Fin 2)
    (bits : Fin (k + 1) → Fin 2) :
    (caiFuActualFreeFixedCapAfterRotation palette k steps right
      zero_pin onePin colour).sourceValue bits =
      right.sourceValue
        (rotateAssignmentN steps
          (Fin.append (m := k + 1) (n := 1)
            bits ![colour])) *
        (if colour = 0 then zeroScalar else oneScalar) := by
  fin_cases colour
  · simpa [caiFuActualFreeFixedCapAfterRotation] using
      (caiFuActualFreeUnaryCapAfterRotation_delta
        palette k steps right zero_pin 0 zeroScalar hzero bits)
  · simpa [caiFuActualFreeFixedCapAfterRotation] using
      (caiFuActualFreeUnaryCapAfterRotation_delta
        palette k steps right onePin 1 oneScalar hone bits)

/-- With nonzero pins supported on `0` and `1`, the capped rotated boundary is nonzero at `bits`
    exactly when the rotated right boundary is nonzero at `bits` with the capped port in state
    `colour`. -/
theorem caiFuActualFreeFixedCapAfterRotation_support_iff
    (palette : Palette F 2) (k steps : ℕ)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => false))
    (zero_pin onePin : PaletteFormalBoundary palette
      (fun _ : Fin 1 => true))
    (zeroScalar oneScalar : F)
    (hzeroScalar : zeroScalar ≠ 0)
    (honeScalar : oneScalar ≠ 0)
    (hzero : ∀ state : Fin 2,
      zero_pin.sourceValue ![state] =
        if state = 0 then zeroScalar else 0)
    (hone : ∀ state : Fin 2,
      onePin.sourceValue ![state] =
        if state = 1 then oneScalar else 0)
    (colour : Fin 2)
    (bits : Fin (k + 1) → Fin 2) :
    (caiFuActualFreeFixedCapAfterRotation palette k steps right
      zero_pin onePin colour).sourceValue bits ≠ 0 ↔
      right.sourceValue
        (rotateAssignmentN steps
          (Fin.append (m := k + 1) (n := 1)
            bits ![colour])) ≠ 0 := by
  rw [caiFuActualFreeFixedCapAfterRotation_value palette k steps
    right zero_pin onePin zeroScalar oneScalar hzero hone]
  have hfactor :
      (if colour = 0 then zeroScalar else oneScalar) ≠ 0 := by
    fin_cases colour <;> simp [hzeroScalar, honeScalar]
  exact mul_ne_zero_iff.trans (and_iff_left hfactor)

end SymPlGH.Bridge
