module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualFirstSign
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualZeroCap
public import SymPlGH.Bridge.Palette.PaletteBlockRotation

/-!
# Physical sign dressing at selected right boundary ports

Cyclically move one selected right port to the first position, attach
an actual binary diagonal sign, and rotate back. The original port
order and right shore are restored exactly.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram.OrderedGadget
open scoped BigOperators

variable {K : Type} [Field K] {palette : Palette K 2}

private theorem rightSign_iterate_add (width steps : ℕ)
    [NeZero width] (port : Fin width) :
    ((finRotate width)^[steps]) port =
      port + Fin.ofNat width steps := by
  have h := rotateAssignmentN_apply
    (domainCardinality := width) steps
    (fun i : Fin width => i) port
  rw [rotateAssignmentN_eq_iterate] at h
  simpa only [Function.comp_def] using h

private theorem rightSign_iterate_width (width : ℕ)
    (port : Fin width) :
    ((finRotate width)^[width]) port = port := by
  cases width with
  | zero => exact port.elim0
  | succ n =>
      have hinst : NeZero (n + 1) := ⟨by omega⟩
      rw [@rightSign_iterate_add (n + 1) (n + 1) hinst port]
      apply Fin.ext
      simp

private theorem rightSign_assignment_restore
    (n : ℕ) (slot : Fin (n + 1))
    (assignment : Fin (n + 1) → Fin 2) :
    rotateAssignmentN ((n + 1) - slot.val)
      (rotateAssignmentN slot.val assignment) = assignment := by
  funext port
  rw [rotateAssignmentN_eq_iterate, rotateAssignmentN_eq_iterate]
  simp only [Function.comp_apply]
  congr 1
  rw [← Function.iterate_add_apply]
  have hsum : slot.val + ((n + 1) - slot.val) = n + 1 := by
    omega
  rw [hsum]
  exact rightSign_iterate_width (n + 1) port

private theorem rightSign_assignment_first
    (n : ℕ) (slot : Fin (n + 1))
    (assignment : Fin (n + 1) → Fin 2) :
    rotateAssignmentN slot.val assignment 0 = assignment slot := by
  have hinst : NeZero (n + 1) := ⟨by omega⟩
  rw [@rotateAssignmentN_apply 2 (n + 1) hinst slot.val assignment 0]
  congr 1
  apply Fin.ext
  simp only [Fin.val_add, Fin.val_zero, Fin.val_ofNat]
  simp [Nat.mod_eq_of_lt slot.isLt]

/-- The exact sign contributed by a Boolean port. -/
def caiFuRightPortSign (bit : Fin 2) : K :=
  if bit = 0 then 1 else -1

/-- An actual sign box at any selected original right port. -/
noncomputable def caiFuActualRightSignAt
    (n : ℕ) (slot : Fin (n + 1))
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 1) => false))
    (sign : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true))
    (wire : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false)) :
    PaletteFormalBoundary palette
      (fun _ : Fin (n + 1) => false) :=
  (((caiFuActualRightFirstBox n
      ((source.rotateN ((n + 1) - slot.val)).relabelColour
        (caiFuAllNegative_rotateWord ((n + 1) - slot.val) (n + 1)))
      sign wire).rotateN slot.val).relabelColour
        (caiFuAllNegative_rotateWord slot.val (n + 1)))

/-- Dressing one selected right port multiplies by its sign and the
actual sign-gadget scale, without changing source coordinate order. -/
theorem caiFuActualRightSignAt_value
    (n : ℕ) (slot : Fin (n + 1))
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 1) => false))
    (sign : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true))
    (wire : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (wireValue : ∀ a b : Fin 2, wire.sourceValue ![a,b] =
      if a = b then 1 else 0)
    (scale : K)
    (signValue : ∀ a b : Fin 2, sign.sourceValue ![a,b] =
      if a = b then (if a = 0 then scale else -scale) else 0)
    (word : Fin (n + 1) → Fin 2) :
    (caiFuActualRightSignAt n slot source sign wire).sourceValue word =
      scale * caiFuRightPortSign (word slot) * source.sourceValue word := by
  unfold caiFuActualRightSignAt
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotateN]
  rw [caiFuActualRightFirstSign_value n _ sign wire wireValue scale signValue]
  simp only [caiFuSignFirst]
  rw [PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotateN,
    rightSign_assignment_restore n slot word,
    rightSign_assignment_first n slot word]
  unfold caiFuRightPortSign
  by_cases hzero : word slot = 0 <;> simp [hzero]

/-- Attach the same actual sign to every selected original right
port. Repeated entries in `ports` are allowed and are dressed again. -/
noncomputable def caiFuActualRightSigns
    (n : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 1) => false))
    (sign : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true))
    (wire : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (ports : List (Fin (n + 1))) :
    PaletteFormalBoundary palette
      (fun _ : Fin (n + 1) => false) :=
  ports.foldl (fun current slot =>
    caiFuActualRightSignAt n slot current sign wire) source

/-- The complete list of actual sign attachments multiplies by one
copy of the sign scale per listed port and by the ordered coordinate
sign product. All original right ports remain in their original order. -/
theorem caiFuActualRightSigns_value
    (n : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 1) => false))
    (sign : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true))
    (wire : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (wireValue : ∀ a b : Fin 2, wire.sourceValue ![a,b] =
      if a = b then 1 else 0)
    (scale : K)
    (signValue : ∀ a b : Fin 2, sign.sourceValue ![a,b] =
      if a = b then (if a = 0 then scale else -scale) else 0)
    (ports : List (Fin (n + 1)))
    (word : Fin (n + 1) → Fin 2) :
    (caiFuActualRightSigns n source sign wire ports).sourceValue word =
      scale ^ ports.length *
        (ports.map (fun slot => caiFuRightPortSign (word slot))).prod *
          source.sourceValue word := by
  induction ports generalizing source with
  | nil =>
      simp [caiFuActualRightSigns]
  | cons slot rest ih =>
      change (caiFuActualRightSigns n
        (caiFuActualRightSignAt n slot source sign wire)
        sign wire rest).sourceValue word = _
      rw [ih, caiFuActualRightSignAt_value n slot source sign wire
        wireValue scale signValue word]
      simp only [List.length_cons, List.map_cons, List.prod_cons,
        pow_succ]
      ring

/-- A right sign resource can be transferred to the left binary box
by the checked actual equality collars before the selected-port fold. -/
noncomputable def caiFuActualRightSignsOfRight
    (n : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 1) => false))
    (rightSign : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (caps : ActualEqualityCaps palette)
    (wire : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (ports : List (Fin (n + 1))) :
    PaletteFormalBoundary palette
      (fun _ : Fin (n + 1) => false) :=
  caiFuActualRightSigns n source
    (caiFuActualLeftBinaryOfRight caps rightSign) wire ports

/-- Attaching sign wires `diag(scale, -scale)` at the listed right ports multiplies the source
    value by `scale ^ ports.length` and the product of the port signs. -/
theorem caiFuActualRightSignsOfRight_value
    (n : ℕ)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 1) => false))
    (rightSign : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (caps : ActualEqualityCaps palette)
    (wire : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (wireValue : ∀ a b : Fin 2, wire.sourceValue ![a,b] =
      if a = b then 1 else 0)
    (scale : K)
    (signValue : ∀ a b : Fin 2, rightSign.sourceValue ![a,b] =
      if a = b then (if a = 0 then scale else -scale) else 0)
    (ports : List (Fin (n + 1)))
    (word : Fin (n + 1) → Fin 2) :
    (caiFuActualRightSignsOfRight n source rightSign caps wire ports).sourceValue
        word =
      scale ^ ports.length *
        (ports.map (fun slot => caiFuRightPortSign (word slot))).prod *
          source.sourceValue word := by
  apply caiFuActualRightSigns_value n source
    (caiFuActualLeftBinaryOfRight caps rightSign) wire
    wireValue scale
  · intro a b
    rw [caiFuActualLeftBinaryOfRight_value]
    exact signValue a b

end SymPlGH.Bridge
