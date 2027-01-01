module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualZeroCap

/-!
# A unit zero cap on the first right port

Rotate the first port to the closing seam and attach the
opposite-side zero pin. The remaining ports retain their original order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram.OrderedGadget

variable {K : Type} [Field K] {palette : Palette K 2}

/-- Move the first port to the last slot and close it against the
supplied actual left pin. -/
def caiFuActualFirstZeroCap (n : ℕ)
    (source : PaletteFormalBoundary palette (fun _ : Fin (n + 2) => false))
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => true)) :
    PaletteFormalBoundary palette (fun _ : Fin (n + 1) => false) :=
  rightFanPinLast palette n ((source.rotateN (n + 1)).relabelColour
    (caiFuAllNegative_rotateWord (n + 1) (n + 2))) pin

/-- A leading-port contraction preserves the order of every other port. -/
theorem cai_fu_rotate_last_bit_to_first {n : ℕ} (x : Fin (n + 1) → Fin 2) (bit : Fin 2) :
    rotateAssignmentN (n + 1) (Fin.append (m := n + 1) (n := 1) x ![bit]) =
      Fin.cons bit x := by
  rw [Fin.append_right_eq_snoc]
  change rotateAssignmentN (n + 1) (Fin.snoc x bit) = Fin.cons bit x
  rw [Fin.snoc_eq_cons_rotate]
  let front : Fin (n + 2) → Fin 2 := Fin.cons bit x
  change rotateAssignmentN (Fin.last (n + 1)).val
    (front ∘ finRotate (n + 2)) = front
  rw [rotateAssignmentN_eq_finCycle]
  funext i
  change front (finRotate (n + 2) (finCycle (Fin.last (n + 1)) i)) = front i
  have lastStep := finRotate_last (n := n + 1)
  rw [finRotate_apply] at lastStep
  rw [finRotate_apply, finCycle_apply, add_assoc, lastStep, add_zero]

/-- The physical cap substitutes zero in exactly the first slot. -/
theorem caiFuActualFirstZeroCap_value (n : ℕ)
    (source : PaletteFormalBoundary palette (fun _ : Fin (n + 2) => false))
    (pin : PaletteFormalBoundary palette (fun _ : Fin 1 => true))
    (pinValue : ∀ bit : Fin 2, pin.sourceValue (fun _ : Fin 1 => bit) =
      if bit = 0 then 1 else 0) (x : Fin (n + 1) → Fin 2) :
    (caiFuActualFirstZeroCap n source pin).sourceValue x = source.sourceValue (Fin.cons 0 x) := by
  unfold caiFuActualFirstZeroCap
  rw [rightFanPinLast_sourceValue_of_delta palette n _ pin 0 pinValue,
    PaletteFormalBoundary.sourceValue_relabelColour, PaletteFormalBoundary.sourceValue_rotateN,
    cai_fu_rotate_last_bit_to_first]

end SymPlGH.Bridge
