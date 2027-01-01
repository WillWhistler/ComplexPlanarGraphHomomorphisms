module

public import SymPlGH.Bridge.Palette.PaletteUnaryCollar

/-!
# A planar unary collar at a selected cyclic port

The last-port collar can be used at any selected boundary port after
moving the outer-face cut. The surviving ports keep their cyclic order:
the first survivor is the port after the closed port, and no arbitrary
boundary permutation is used.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F] {d : ℕ}

/-- Cyclic clicks that move the selected old port to the last place. -/
def selectedUnaryShift (n : ℕ) (port : Fin (n + 1)) : Fin (n + 1) :=
  ⟨n - port.val, by omega⟩

/-- The physical rotation of old ports before the last-port collar. -/
def selectedUnaryCycle (n : ℕ) (port : Fin (n + 1)) :
    Equiv.Perm (Fin (n + 1)) :=
  finCycle (selectedUnaryShift n port)

/-- The surviving old port at each new ordered boundary position. -/
def selectedUnarySurvivor (n : ℕ) (port : Fin (n + 1))
    (j : Fin n) : Fin (n + 1) :=
  (selectedUnaryCycle n port).symm j.castSucc

/-- The exact old word in the cyclic order retained by the collar. -/
def selectedUnaryWord (n : ℕ) (port : Fin (n + 1))
    (word : Fin (n + 1) → Bool) : Fin n → Bool :=
  fun j => word (selectedUnarySurvivor n port j)

/-- Restore an old physical assignment from the surviving cyclic word
and the value inserted at the closed port. -/
def selectedUnaryFill (n : ℕ) (port : Fin (n + 1))
    (boundary : Fin n → Domain d) (x : Domain d) :
    Fin (n + 1) → Domain d :=
  (Fin.snoc boundary x) ∘ selectedUnaryCycle n port

/-- Contract the selected port against a unary after a cyclic turn. -/
def selectedUnaryContraction (n : ℕ) (port : Fin (n + 1))
    (tensor : (Fin (n + 1) → Domain d) → F)
    (probe : Domain d → F) :
    (Fin n → Domain d) → F :=
  fun boundary => ∑ x : Domain d,
    tensor (selectedUnaryFill n port boundary x) *
      probe x

/-- The chosen original port is exactly the last rotated port. -/
theorem selectedUnaryCycle_port (n : ℕ)
    (port : Fin (n + 1)) :
    selectedUnaryCycle n port port = Fin.last n := by
  rw [selectedUnaryCycle, finCycle_apply]
  apply Fin.ext
  simp only [Fin.val_add, selectedUnaryShift,
    Fin.val_last]
  have hsum : port.val + (n - port.val) = n := by omega
  rw [hsum, Nat.mod_eq_of_lt (Nat.lt_succ_self n)]

/-- The restored assignment puts the contracted value at the selected
physical port. -/
@[simp] theorem selectedUnaryFill_port (n : ℕ)
    (port : Fin (n + 1)) (boundary : Fin n → Domain d)
    (x : Domain d) :
    selectedUnaryFill n port boundary x port = x := by
  simp only [selectedUnaryFill, Function.comp_apply,
    selectedUnaryCycle_port, Fin.snoc_last]

/-- Every surviving physical port gets its specified boundary value. -/
@[simp] theorem selectedUnaryFill_survivor (n : ℕ)
    (port : Fin (n + 1)) (boundary : Fin n → Domain d)
    (x : Domain d) (j : Fin n) :
    selectedUnaryFill n port boundary x
      (selectedUnarySurvivor n port j) = boundary j := by
  simp [selectedUnaryFill, selectedUnarySurvivor]

private theorem selectedUnaryTensor_iterate_apply
    (n steps : ℕ)
    (tensor : (Fin (n + 1) → Domain d) → F)
    (assignment : Fin (n + 1) → Domain d) :
    ((fun value => rotateBoundaryTensorLinear (F := F) (d := d)
      (n + 1) value)^[steps]) tensor assignment =
      tensor (assignment ∘ (finRotate (n + 1))^[steps]) := by
  induction steps generalizing assignment with
  | zero => rfl
  | succ steps ih =>
      rw [Function.iterate_succ_apply']
      change ((fun value => rotateBoundaryTensorLinear (F := F)
        (d := d) (n + 1) value)^[steps]) tensor
          (assignment ∘ finRotate (n + 1)) = _
      rw [ih]
      congr 1
      funext j
      simp only [Function.comp_apply]
      rw [Function.iterate_succ_apply']

private theorem selectedUnaryColour_iterate_apply
    (n steps : ℕ) (word : Fin (n + 1) → Bool)
    (j : Fin (n + 1)) :
    (rotateBoundaryColour^[steps]) word j =
      word (((finRotate (n + 1)).symm)^[steps] j) := by
  induction steps generalizing j with
  | zero => rfl
  | succ steps ih =>
      rw [Function.iterate_succ_apply']
      change ((rotateBoundaryColour^[steps]) word)
        ((finRotate (n + 1)).symm j) = _
      rw [ih]
      congr 1

private theorem selectedUnaryCycle_symm_eq_iterate
    (n : ℕ) (shift : Fin (n + 1)) (j : Fin (n + 1)) :
    (((finRotate (n + 1)).symm)^[shift.val]) j =
      (finCycle shift).symm j := by
  have hright : Function.RightInverse
      (⇑(finRotate (n + 1)).symm)
      (⇑(finRotate (n + 1))) :=
    (finRotate (n + 1)).apply_symm_apply
  have hiter := hright.iterate shift.val j
  apply (finCycle shift).injective
  calc
    (finCycle shift)
        ((((finRotate (n + 1)).symm)^[shift.val]) j) =
      ((⇑(finRotate (n + 1)))^[shift.val])
        ((((finRotate (n + 1)).symm)^[shift.val]) j) := by
          rw [← finCycle_eq_finRotate_iterate]
    _ = j := hiter
    _ = (finCycle shift) ((finCycle shift).symm j) :=
      ((finCycle shift).apply_symm_apply j).symm

/-- The cyclic survivor list starts immediately after the closed port.
Its explicit order is the old order advanced by `j + 1` positions. -/
theorem selectedUnarySurvivor_eq_add (n : ℕ)
    (port : Fin (n + 1)) (j : Fin n) :
    selectedUnarySurvivor n port j =
      port + (Fin.ofNat (n + 1) (j.val + 1)) := by
  apply (selectedUnaryCycle n port).injective
  have hleft :
      selectedUnaryCycle n port
        (selectedUnarySurvivor n port j) = j.castSucc := by
    simp [selectedUnarySurvivor]
  rw [hleft]
  have hshift : port + selectedUnaryShift n port = Fin.last n := by
    simpa only [selectedUnaryCycle, finCycle_apply] using
      selectedUnaryCycle_port n port
  have hlast :
      Fin.last n + Fin.ofNat (n + 1) (j.val + 1) =
        j.castSucc := by
    apply Fin.ext
    change (n + (j.val + 1) % (n + 1)) % (n + 1) = j.val
    have hj : j.val + 1 < n + 1 := by omega
    rw [Nat.mod_eq_of_lt hj]
    have hsum : n + (j.val + 1) = (n + 1) + j.val := by omega
    rw [hsum]
    simp
  calc
    j.castSucc = Fin.last n + Fin.ofNat (n + 1) (j.val + 1) := hlast.symm
    _ = selectedUnaryCycle n port
          (port + Fin.ofNat (n + 1) (j.val + 1)) := by
        rw [selectedUnaryCycle, finCycle_apply]
        calc
          Fin.last n + Fin.ofNat (n + 1) (j.val + 1) =
              (port + selectedUnaryShift n port) +
                Fin.ofNat (n + 1) (j.val + 1) := by rw [hshift]
          _ = (port + Fin.ofNat (n + 1) (j.val + 1)) +
                selectedUnaryShift n port := by ac_rfl

/-- A genuine opposite-colour unary closes a selected boundary port,
leaving the cyclically ordered survivors as an actual planar boundary. -/
theorem actualBoundaryValues_selectedUnaryContraction
    (palette : Palette F d) (n : ℕ)
    (word : Fin (n + 1) → Bool)
    (port : Fin (n + 1))
    (tensor : (Fin (n + 1) → Domain d) → F)
    (probe : Domain d → F)
    (htensor : tensor ∈
      actualBoundaryValues palette (n + 1) word)
    (hprobe : (fun assignment : Fin 1 → Domain d => probe (assignment 0)) ∈
      actualBoundaryValues palette 1 ![!word port]) :
    selectedUnaryContraction n port tensor probe ∈
      actualBoundaryValues palette n
        (selectedUnaryWord n port word) := by
  let shift := selectedUnaryShift n port
  let cycle := selectedUnaryCycle n port
  have hcolour (j : Fin (n + 1)) :
      (rotateBoundaryColour^[shift.val]) word j =
        word (cycle.symm j) := by
    rw [selectedUnaryColour_iterate_apply]
    exact congrArg word
      (selectedUnaryCycle_symm_eq_iterate n shift j)
  have htensor' :
      ((fun value => rotateBoundaryTensorLinear (F := F) (d := d)
        (n + 1) value)^[shift.val]) tensor =
        fun assignment => tensor (assignment ∘ cycle) := by
    funext assignment
    rw [selectedUnaryTensor_iterate_apply]
    congr 1
    funext j
    rw [← finCycle_eq_finRotate_iterate (k := shift)]
    rfl
  have hlast :
      ((rotateBoundaryColour^[shift.val]) word)
        (Fin.last n) = word port := by
    rw [hcolour]
    have hport : cycle.symm (Fin.last n) = port := by
      rw [← selectedUnaryCycle_port n port]
      exact cycle.symm_apply_apply port
    rw [hport]
  have h := actualBoundaryValues_rotatedUnaryCollar
    palette word shift.val tensor
    (fun assignment : Fin 1 → Domain d => probe (assignment 0))
    htensor (by simpa only [hlast] using hprobe)
  change (fun boundary => ∑ x : Domain d,
      tensor (selectedUnaryFill n port boundary x) * probe x) ∈
    actualBoundaryValues palette n
      (fun j => word (cycle.symm j.castSucc))
  simpa only [selectedUnaryFill, htensor', hcolour,
    Matrix.cons_val_zero] using h

end SymPlGH.Bridge
