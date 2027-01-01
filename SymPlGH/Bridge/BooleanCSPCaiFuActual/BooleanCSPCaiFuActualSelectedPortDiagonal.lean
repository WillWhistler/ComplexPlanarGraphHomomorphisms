module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualSelectedPortSign

/-!
# Actual arbitrary diagonal action at an ordered right port

The sign-only action is extended to a named binary right diagonal
through unit equality collars. The selected port and the original
cyclic boundary order are preserved exactly.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram.OrderedGadget
open scoped BigOperators

noncomputable section

variable {K : Type} [Field K] {palette : Palette K 2}

private theorem diagonalRotate_restore
    (n : ℕ) (slot : Fin (n + 1))
    (assignment : Fin (n + 1) → Fin 2) :
    rotateAssignmentN ((n + 1) - slot.val)
      (rotateAssignmentN slot.val assignment) = assignment := by
  funext port
  rw [rotateAssignmentN_eq_iterate, rotateAssignmentN_eq_iterate]
  simp only [Function.comp_apply]
  congr 1
  rw [← Function.iterate_add_apply]
  have hsum : slot.val + ((n + 1) - slot.val) = n + 1 := by omega
  rw [hsum]
  cases n with
  | zero => fin_cases port; rfl
  | succ k =>
      have hinst : NeZero (k + 2) := ⟨by omega⟩
      have h := rotateAssignmentN_apply
        (domainCardinality := k + 2) (k + 2)
        (fun i : Fin (k + 2) => i) port
      rw [rotateAssignmentN_eq_iterate] at h
      simpa [Fin.ext_iff] using h

private theorem diagonalRotate_first
    (n : ℕ) (slot : Fin (n + 1))
    (assignment : Fin (n + 1) → Fin 2) :
    rotateAssignmentN slot.val assignment 0 = assignment slot := by
  have hinst : NeZero (n + 1) := ⟨by omega⟩
  rw [@rotateAssignmentN_apply 2 (n + 1) hinst slot.val assignment 0]
  congr 1
  apply Fin.ext
  simp only [Fin.val_add, Fin.val_zero, Fin.val_ofNat]
  simp [Nat.mod_eq_of_lt slot.isLt]

/-- A left binary box acts on any selected right port after a cyclic
rotation, and the original ordered boundary is restored. -/
def caiFuActualRightBoxAt
    (n : ℕ) (slot : Fin (n + 1))
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 1) => false))
    (box : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false)) :
    PaletteFormalBoundary palette
      (fun _ : Fin (n + 1) => false) :=
  (((caiFuActualRightFirstBox n
      ((source.rotateN ((n + 1) - slot.val)).relabelColour
        (caiFuAllNegative_rotateWord ((n + 1) - slot.val) (n + 1)))
      box wire).rotateN slot.val).relabelColour
        (caiFuAllNegative_rotateWord slot.val (n + 1)))

/-- An actual diagonal box multiplies by its scaled entry at the selected port
and preserves the remaining ordered ports. -/
theorem caiFuActualRightBoxAt_scaledDiagonal_value
    (n : ℕ) (slot : Fin (n + 1))
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 1) => false))
    (box : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (wire : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (hwire : ∀ a b : Fin 2,
      wire.sourceValue ![a,b] = if a = b then 1 else 0)
    (scale z : K)
    (hbox : ∀ a b : Fin 2,
      box.sourceValue ![a,b] =
        if a = b then scale * (if a = 0 then 1 else z) else 0)
    (word : Fin (n + 1) → Fin 2) :
    (caiFuActualRightBoxAt n slot source box wire).sourceValue word =
      scale * (if word slot = 0 then 1 else z) * source.sourceValue word := by
  unfold caiFuActualRightBoxAt
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotateN]
  rw [caiFuActualRightFirstBox_value n _ box wire hwire]
  simp_rw [hbox]
  rw [Finset.sum_eq_single
    (rotateAssignmentN slot.val word 0)]
  · rw [ite_eq_left rfl, Fin.cons_self_tail]
    rw [PaletteFormalBoundary.sourceValue_relabelColour,
      PaletteFormalBoundary.sourceValue_rotateN,
      diagonalRotate_restore n slot word,
      diagonalRotate_first n slot word]
    ring
  · intro other _ hother
    simp [hother]
  · simp

/-- A right diagonal corolla is turned to the left shore with the
actual unit caps, then applied at a chosen right port. -/
def caiFuActualRightDiagonalAt
    (caps : ActualEqualityCaps palette)
    (n : ℕ) (slot : Fin (n + 1))
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 1) => false))
    (diagonal : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false)) :
    PaletteFormalBoundary palette (fun _ : Fin (n + 1) => false) :=
  caiFuActualRightBoxAt n slot source
    (caiFuActualLeftBinaryOfRight caps diagonal) (caps.cap true)

/-- The diagonal action keeps the actual scalar of the diagonal boundary. -/
theorem caiFuActualRightDiagonalAt_scaledValue
    (caps : ActualEqualityCaps palette)
    (n : ℕ) (slot : Fin (n + 1))
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 1) => false))
    (diagonal : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (scale z : K)
    (hdiag : ∀ a b : Fin 2,
      diagonal.sourceValue ![a,b] =
        if a = b then scale * (if a = 0 then 1 else z) else 0)
    (word : Fin (n + 1) → Fin 2) :
    (caiFuActualRightDiagonalAt caps n slot source diagonal).sourceValue word =
      scale * (if word slot = 0 then 1 else z) * source.sourceValue word := by
  exact caiFuActualRightBoxAt_scaledDiagonal_value n slot source
    (caiFuActualLeftBinaryOfRight caps diagonal) (caps.cap true)
    (by intro a b
        simpa using congrFun (caps.value true) ![a,b]) scale z
    (by intro a b
        rw [caiFuActualLeftBinaryOfRight_value]
        exact hdiag a b) word

/-- Attaching the diagonal `diag(1, z)` at a selected right port multiplies the source value by `1`
    or `z` according to the state at that port. -/
theorem caiFuActualRightDiagonalAt_value
    (caps : ActualEqualityCaps palette)
    (n : ℕ) (slot : Fin (n + 1))
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 1) => false))
    (diagonal : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (z : K)
    (hdiag : ∀ a b : Fin 2,
      diagonal.sourceValue ![a,b] =
        if a = b then (if a = 0 then 1 else z) else 0)
    (word : Fin (n + 1) → Fin 2) :
    (caiFuActualRightDiagonalAt caps n slot source diagonal).sourceValue word =
      (if word slot = 0 then 1 else z) * source.sourceValue word := by
  simpa only [one_mul] using
    caiFuActualRightDiagonalAt_scaledValue caps n slot source diagonal 1 z
      (fun a b => by simpa only [one_mul] using hdiag a b) word

end

end SymPlGH.Bridge
