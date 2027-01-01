module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualLastBitFlip
public import SymPlGH.Bridge.Palette.PaletteBlockRotation

/-!
# A planar flip at one selected original right port

Rotate the selected port to the final position, use the two-collar
single-bit flip, then rotate the boundary back. The external order
and all-right shore are restored exactly.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram.OrderedGadget
open SymPlGH.GHStatement

variable {K : Type} [Field K] {palette : Palette K 2}

/-- The singleton Boolean XOR mask for one original port. -/
def caiFuSinglePortMask (n : ℕ) (slot : Fin (n + 2)) :
    Fin (n + 2) → Fin 2 :=
  fun i => if i = slot then 1 else 0

private theorem modifiedLast_apply (n : ℕ)
    (bits : Fin (n + 2) → Fin 2) (i : Fin (n + 2)) :
    Fin.snoc (Fin.init bits)
        (bits (Fin.last (n + 1)) + 1) i =
      bits i + if i = Fin.last (n + 1) then 1 else 0 := by
  cases i using Fin.lastCases with
  | last => simp
  | cast j =>
      have hne : j.castSucc ≠ Fin.last (n + 1) := Fin.castSucc_ne_last j
      simp [Fin.init, hne]

private theorem rotate_restore (n : ℕ) (slot : Fin (n + 2))
    (bits : Fin (n + 2) → Fin 2) (i : Fin (n + 2)) :
    rotateAssignmentN (n + 1 - slot.val)
        (rotateAssignmentN (slot.val + 1) bits) i = bits i := by
  have hinst : NeZero (n + 2) := ⟨by omega⟩
  rw [@rotateAssignmentN_apply 2 (n + 2) hinst
    (n + 1 - slot.val) (rotateAssignmentN (slot.val + 1) bits) i,
    @rotateAssignmentN_apply 2 (n + 2) hinst
      (slot.val + 1) bits
      (i + Fin.ofNat (n + 2) (n + 1 - slot.val))]
  congr 1
  have hsum : (n + 1 - slot.val) + (slot.val + 1) = n + 2 := by omega
  have hzero :
      Fin.ofNat (n + 2) (n + 1 - slot.val) +
        Fin.ofNat (n + 2) (slot.val + 1) = 0 := by
    apply Fin.ext
    simp [Fin.val_add, hsum]
  rw [add_assoc, hzero, add_zero]

private theorem rotateSlot_last (n : ℕ) (slot : Fin (n + 2)) :
    slot + Fin.ofNat (n + 2) (n + 1 - slot.val) =
      Fin.last (n + 1) := by
  apply Fin.ext
  rw [Fin.val_add]
  have ht : n + 1 - slot.val < n + 2 := by omega
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt ht]
  have hsum : slot.val + (n + 1 - slot.val) = n + 1 := by omega
  rw [hsum, Nat.mod_eq_of_lt (by omega : n + 1 < n + 2)]
  rfl

private theorem rotateModifiedLast_eq_singleMask (n : ℕ)
    (slot : Fin (n + 2)) (bits : Fin (n + 2) → Fin 2) :
    rotateAssignmentN (n + 1 - slot.val)
        (Fin.snoc (Fin.init (rotateAssignmentN (slot.val + 1) bits))
          (rotateAssignmentN (slot.val + 1) bits (Fin.last (n + 1)) + 1)) =
      binaryXor bits (caiFuSinglePortMask n slot) := by
  have hinst : NeZero (n + 2) := ⟨by omega⟩
  funext i
  rw [@rotateAssignmentN_apply 2 (n + 2) hinst
    (n + 1 - slot.val)
    (Fin.snoc (Fin.init (rotateAssignmentN (slot.val + 1) bits))
      (rotateAssignmentN (slot.val + 1) bits (Fin.last (n + 1)) + 1)) i,
    modifiedLast_apply]
  have hlast : i + Fin.ofNat (n + 2) (n + 1 - slot.val) =
      Fin.last (n + 1) ↔ i = slot := by
    rw [← rotateSlot_last n slot]
    constructor
    · exact add_right_cancel
    · intro h
      rw [h]
  simp only [hlast]
  have hrotate := @rotateAssignmentN_apply 2 (n + 2) hinst
    (n + 1 - slot.val) (rotateAssignmentN (slot.val + 1) bits) i
  rw [← hrotate, rotate_restore n slot bits i]
  rfl

/-- Literal planar one-port flip, with no other source port
permuted. -/
noncomputable def caiFuActualSelectedBitFlip (n : ℕ)
    (slot : Fin (n + 2))
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (diseq : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true))
    (rightEq : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false)) :
    PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false) :=
  (((caiFuActualLastBitFlip n
      ((source.rotateN (n + 1 - slot.val)).relabelColour
        (caiFuAllNegative_rotateWord (n + 1 - slot.val) (n + 2)))
      diseq rightEq).rotateN (slot.val + 1)).relabelColour
        (caiFuAllNegative_rotateWord (slot.val + 1) (n + 2)))

/-- Exact selected-port XOR and its single disequality scalar. -/
theorem caiFuActualSelectedBitFlip_value (n : ℕ)
    (slot : Fin (n + 2))
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (diseq : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true))
    (rightEq : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (scalar : K)
    (hdiseq : ∀ u v : Fin 2,
      diseq.sourceValue ![u,v] = scalar * (if u ≠ v then 1 else 0))
    (hright : ∀ u v : Fin 2,
      rightEq.sourceValue ![u,v] = if u = v then 1 else 0)
    (bits : Fin (n + 2) → Fin 2) :
    (caiFuActualSelectedBitFlip n slot source diseq rightEq).sourceValue bits =
      scalar * source.sourceValue
        (binaryXor bits (caiFuSinglePortMask n slot)) := by
  unfold caiFuActualSelectedBitFlip
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotateN,
    caiFuActualLastBitFlip_value n _ diseq rightEq scalar hdiseq hright,
    PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotateN,
    rotateModifiedLast_eq_singleMask]

end SymPlGH.Bridge
