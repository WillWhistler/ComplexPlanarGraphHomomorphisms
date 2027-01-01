module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualZeroCap

/-!
# Ordered zero pins on actual right boundaries

Rotating the selected port to the seam and capping it gives the
cyclic complement. A second rotation restores the original cut
and retains every other port in increasing order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram.OrderedGadget

variable {K : Type} [Field K] {palette : Palette K 2}

/-- Pin the chosen original port to zero and preserve the order of
the other external ports. -/
def caiFuActualOrderedZeroPin (k : ℕ)
    (source : PaletteFormalBoundary palette (fun _ : Fin (k + 2) => false))
    (pin : CaiFuZeroPinResource palette) (port : Fin (k + 2)) :
    PaletteFormalBoundary palette (fun _ : Fin (k + 1) => false) :=
  let capped := caiFuActualZeroCapAfterRotation palette k (k + 1 - port.val) source pin
  (capped.rotateN port.val).relabelColour (caiFuAllNegative_rotateWord port.val (k + 1))

private theorem rotate_index_val {n : ℕ} [NeZero n] (i : Fin n) (steps : ℕ) :
    (i + Fin.ofNat n steps).val = (i.val + steps) % n := by
  simp [Fin.val_add, Nat.add_mod_mod]

private theorem rotate_pin_assignment (k : ℕ) (port : Fin (k + 2)) (bits : Fin (k + 1) → Fin 2) :
    rotateAssignmentN (k + 1 - port.val)
      (Fin.append (m := k + 1) (n := 1) (rotateAssignmentN port.val bits) ![(0 : Fin 2)]) =
        Fin.insertNth port 0 bits := by
  funext i
  by_cases selected : i = port
  · subst i
    rw [Fin.insertNth_apply_same]
    exact caiFuRotatedZeroAssignment_selectedPort k port (rotateAssignmentN port.val bits)
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq selected
    rw [Fin.insertNth_apply_succAbove, rotateAssignmentN_apply]
    have portBound : port.val ≤ k + 1 := by omega
    by_cases earlier : j.castSucc < port
    · have before : j.val < port.val := earlier
      let slot : Fin (k + 1) := ⟨j.val + (k + 1 - port.val), by omega⟩
      have shifted : port.succAbove j + Fin.ofNat (k + 2) (k + 1 - port.val) =
          Fin.castAdd 1 slot := by
        apply Fin.ext
        rw [rotate_index_val, Fin.succAbove_of_castSucc_lt _ _ earlier]
        change (j.val + (k + 1 - port.val)) % (k + 2) = j.val + (k + 1 - port.val)
        exact Nat.mod_eq_of_lt (by omega)
      rw [shifted, Fin.append_left, rotateAssignmentN_apply]
      congr 1
      apply Fin.ext
      rw [rotate_index_val]
      change (j.val + (k + 1 - port.val) + port.val) % (k + 1) = j.val
      rw [show j.val + (k + 1 - port.val) + port.val = j.val + (k + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    · have after : port ≤ j.castSucc := le_of_not_gt earlier
      have below : port.val ≤ j.val := after
      let slot : Fin (k + 1) := ⟨j.val - port.val, by omega⟩
      have shifted : port.succAbove j + Fin.ofNat (k + 2) (k + 1 - port.val) =
          Fin.castAdd 1 slot := by
        apply Fin.ext
        rw [rotate_index_val, Fin.succAbove_of_le_castSucc _ _ after]
        change (j.val + 1 + (k + 1 - port.val)) % (k + 2) = j.val - port.val
        rw [show j.val + 1 + (k + 1 - port.val) = (j.val - port.val) + (k + 2) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val - port.val < k + 2)]
      rw [shifted, Fin.append_left, rotateAssignmentN_apply]
      congr 1
      apply Fin.ext
      rw [rotate_index_val]
      change (j.val - port.val + port.val) % (k + 1) = j.val
      rw [Nat.sub_add_cancel below, Nat.mod_eq_of_lt j.isLt]

/-- The exact ordered value with the one selected position pinned. -/
theorem caiFuActualOrderedZeroPin_value (k : ℕ)
    (source : PaletteFormalBoundary palette (fun _ : Fin (k + 2) => false))
    (pin : CaiFuZeroPinResource palette) (port : Fin (k + 2)) (bits : Fin (k + 1) → Fin 2) :
    (caiFuActualOrderedZeroPin k source pin port).sourceValue bits =
      source.sourceValue (Fin.insertNth port 0 bits) := by
  rw [caiFuActualOrderedZeroPin, PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotateN, caiFuActualZeroCapAfterRotation_value,
    rotate_pin_assignment]

end SymPlGH.Bridge
