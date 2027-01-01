module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateActualPin
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualDistinctValueTrace
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBooleanTableauCoordinate

/-!
# An all-one trace at an ordered physical port

A named left EQ₁ row caps one selected port of an actual right
boundary. The two clockwise rotations restore the original order of
every surviving port. The resulting table is exactly the sum of the
zero and one sections, with no scalar correction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram.OrderedGadget

variable {K : Type} [Field K] {palette : Palette K 2}

private theorem caiFuCopyRotate_index_val
    {n : ℕ} [NeZero n] (i : Fin n) (steps : ℕ) :
    (i + Fin.ofNat n steps).val = (i.val + steps) % n := by
  simp [Fin.val_add, Nat.add_mod_mod]

/-- The rotation used by a selected cap puts an arbitrary state at
the selected old port and preserves the `Fin.removeNth` order of the
remaining ports. -/
theorem caiFuOrderedCopyTrace_assignment
    (k : ℕ) (port : Fin (k + 2))
    (bits : Fin (k + 1) → Fin 2) (state : Fin 2) :
    rotateAssignmentN (k + 1 - port.val)
      (Fin.append (m := k + 1) (n := 1)
        (rotateAssignmentN port.val bits) ![state]) =
      Fin.insertNth port state bits := by
  funext i
  by_cases selected : i = port
  · subst i
    rw [Fin.insertNth_apply_same]
    rw [rotateAssignmentN_apply]
    have hindex : port + Fin.ofNat (k + 2)
        (k + 1 - port.val) = Fin.last (k + 1) := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_ofNat, Fin.last]
      have hport := port.isLt
      have hsmall : k + 1 - port.val < k + 2 := by omega
      rw [Nat.mod_eq_of_lt hsmall]
      have hsum : port.val + (k + 1 - port.val) = k + 1 := by omega
      rw [hsum, Nat.mod_eq_of_lt (by omega : k + 1 < k + 2)]
    rw [hindex]
    have hlast : Fin.last (k + 1) =
        Fin.natAdd (k + 1) (0 : Fin 1) := Fin.ext rfl
    rw [hlast, Fin.append_right]
    rfl
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq selected
    rw [Fin.insertNth_apply_succAbove, rotateAssignmentN_apply]
    have portBound : port.val ≤ k + 1 := by omega
    by_cases earlier : j.castSucc < port
    · have before : j.val < port.val := earlier
      let slot : Fin (k + 1) :=
        ⟨j.val + (k + 1 - port.val), by omega⟩
      have shifted : port.succAbove j +
          Fin.ofNat (k + 2) (k + 1 - port.val) =
            Fin.castAdd 1 slot := by
        apply Fin.ext
        rw [caiFuCopyRotate_index_val,
          Fin.succAbove_of_castSucc_lt _ _ earlier]
        change (j.val + (k + 1 - port.val)) % (k + 2) =
          j.val + (k + 1 - port.val)
        simp [Nat.mod_eq_of_lt (by omega :
          j.val + (k + 1 - port.val) < k + 2)]
      rw [shifted, Fin.append_left, rotateAssignmentN_apply]
      congr 1
      apply Fin.ext
      rw [caiFuCopyRotate_index_val]
      change (j.val + (k + 1 - port.val) + port.val) %
          (k + 1) = j.val
      rw [show j.val + (k + 1 - port.val) + port.val =
          j.val + (k + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    · have after : port ≤ j.castSucc := le_of_not_gt earlier
      have below : port.val ≤ j.val := after
      let slot : Fin (k + 1) :=
        ⟨j.val - port.val, by omega⟩
      have shifted : port.succAbove j +
          Fin.ofNat (k + 2) (k + 1 - port.val) =
            Fin.castAdd 1 slot := by
        apply Fin.ext
        rw [caiFuCopyRotate_index_val,
          Fin.succAbove_of_le_castSucc _ _ after]
        change (j.val + 1 + (k + 1 - port.val)) % (k + 2) =
          j.val - port.val
        rw [show j.val + 1 + (k + 1 - port.val) =
            (j.val - port.val) + (k + 2) by omega,
          Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : j.val - port.val < k + 2)]
      rw [shifted, Fin.append_left, rotateAssignmentN_apply]
      congr 1
      apply Fin.ext
      rw [caiFuCopyRotate_index_val]
      change (j.val - port.val + port.val) % (k + 1) = j.val
      rw [Nat.sub_add_cancel below, Nat.mod_eq_of_lt j.isLt]

/-- A literal actual boundary that traces any selected physical
right port with the named left EQ₁ row. -/
def caiFuActualOrderedCopyTrace (k : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => false))
    (copyOne : CaiFuNamedLeftCopyOne palette)
    (port : Fin (k + 2)) :
    PaletteFormalBoundary palette
      (fun _ : Fin (k + 1) => false) :=
  let rotated := (source.rotateN (k + 1 - port.val)).relabelColour
    (caiFuAllNegative_rotateWord (k + 1 - port.val) (k + 2))
  let capped := rightFanPinLast palette k rotated copyOne.boundary
  (capped.rotateN port.val).relabelColour
    (caiFuAllNegative_rotateWord port.val (k + 1))

/-- The selected physical trace has the exact ordered section sum,
including the scalar of the original source table. -/
theorem caiFuActualOrderedCopyTrace_value (k : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => false))
    (copyOne : CaiFuNamedLeftCopyOne palette)
    (port : Fin (k + 2))
    (bits : Fin (k + 1) → Fin 2) :
    (caiFuActualOrderedCopyTrace k source copyOne port).sourceValue
        bits =
      source.sourceValue (Fin.insertNth port 0 bits) +
        source.sourceValue (Fin.insertNth port 1 bits) := by
  rw [caiFuActualOrderedCopyTrace,
    PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotateN,
    caiFuActualCopyOneTraceLast_value]
  simp only [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotateN]
  rw [caiFuOrderedCopyTrace_assignment k port bits 0,
    caiFuOrderedCopyTrace_assignment k port bits 1]

end SymPlGH.Bridge
