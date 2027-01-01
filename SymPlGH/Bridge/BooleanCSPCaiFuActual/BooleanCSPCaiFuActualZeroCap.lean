module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualParityReadout
public import SymPlGH.Bridge.Palette.PaletteRightFanIdentityPinLast
public import SymPlGH.Bridge.Palette.PaletteBlockRotation

/-!
# One physical zero cap in Cai–Fu Lemma 3.1

`[1,0]` is a named left `EQᶜ` corolla. Juxtaposing it with a
right-shore source boundary and closing the adjacent final pair
substitutes zero into that source port. The remaining right ports
keep their clockwise order. Combining this cap with the parity
readout proves the first-branch one-pin construction when the chosen
minimum odd support word has one trailing zero.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu


variable {F : Type} [Field F]

/-- A named unit-weight zero pin from the left `EQᶜ` palette. -/
structure CaiFuZeroPinResource (palette : Palette F 2) where
  label : Fin palette.left.length
  arityEq : (palette.left.get label).arity = 1
  table : ∀ state : Fin 2,
    (palette.left.get label).table
        (![state] ∘ Fin.cast arityEq) =
      if state = 0 then 1 else 0

/-- The zero pin as an actual, planar, one-port palette corolla. -/
def CaiFuZeroPinResource.boundary
    {palette : Palette F 2} (pin : CaiFuZeroPinResource palette) :
    PaletteFormalBoundary palette (fun _ : Fin 1 => true) :=
  PaletteFormalBoundary.paletteCorollaBoundaryAtArity palette false
    pin.label 1 pin.arityEq

/-- The zero pin has the unary value `[1, 0]`. -/
theorem CaiFuZeroPinResource.boundary_table
    {palette : Palette F 2} (pin : CaiFuZeroPinResource palette)
    (state : Fin 2) :
    pin.boundary.sourceValue (fun _ : Fin 1 => state) =
      if state = 0 then 1 else 0 := by
  have hsource : pin.boundary.sourceValue =
      fun assignment => (palette.left.get pin.label).table
        (assignment ∘ Fin.cast pin.arityEq) := by
    simpa [CaiFuZeroPinResource.boundary, paletteSide] using
      (PaletteFormalBoundary.paletteCorollaBoundaryAtArity_sourceValue
        palette false pin.label 1 pin.arityEq)
  rw [hsource]
  have hfun : (fun _ : Fin 1 => state) = ![state] := by
    funext index
    fin_cases index
    rfl
  rw [hfun]
  exact pin.table state

/-- One literal planar cap on the final right-shore source port. -/
def caiFuActualZeroCapLast (palette : Palette F 2) (k : ℕ)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => false))
    (pin : CaiFuZeroPinResource palette) :
    PaletteFormalBoundary palette
      (fun _ : Fin (k + 1) => false) :=
  rightFanPinLast palette k right pin.boundary

/-- Capping the last port by the zero pin gives at an assignment the boundary value with `0`
    appended. -/
theorem caiFuActualZeroCapLast_value
    (palette : Palette F 2) (k : ℕ)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => false))
    (pin : CaiFuZeroPinResource palette)
    (assignment : Fin (k + 1) → Fin 2) :
    (caiFuActualZeroCapLast palette k right pin).sourceValue
        assignment =
      right.sourceValue
        (Fin.append (m := k + 1) (n := 1)
          assignment ![(0 : Fin 2)]) := by
  exact rightFanPinLast_sourceValue_of_delta
    palette k right pin.boundary 0 pin.boundary_table assignment

/-- Rotation of a uniform right-shore boundary preserves its colour
word, so any chosen cyclic cut can precede the final-port zero cap. -/
theorem caiFuAllNegative_rotateWord (steps arity : ℕ) :
    rotateBoundaryWordN steps
        (fun _ : Fin arity => false) =
      (fun _ : Fin arity => false) := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      change rotateBoundaryWordN steps
        (rotateBoundaryColour (fun _ : Fin arity => false)) = _
      have hrotate :
          rotateBoundaryColour (fun _ : Fin arity => false) =
            (fun _ : Fin arity => false) := by
        funext port
        rfl
      rw [hrotate]
      exact ih

/-- Cap the final port after physically rotating the source's
outer-face cut. This is the one-step operation for choosing an
arbitrary original zero position. -/
def caiFuActualZeroCapAfterRotation
    (palette : Palette F 2) (k steps : ℕ)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => false))
    (pin : CaiFuZeroPinResource palette) :
    PaletteFormalBoundary palette
      (fun _ : Fin (k + 1) => false) :=
  caiFuActualZeroCapLast palette k
    ((right.rotateN steps).relabelColour
      (caiFuAllNegative_rotateWord steps (k + 2))) pin

/-- Exact value of the selected cap: the cap substitutes zero in
the last slot of the rotated boundary assignment. -/
theorem caiFuActualZeroCapAfterRotation_value
    (palette : Palette F 2) (k steps : ℕ)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin (k + 2) => false))
    (pin : CaiFuZeroPinResource palette)
    (bits : Fin (k + 1) → Fin 2) :
    (caiFuActualZeroCapAfterRotation palette k steps right pin).sourceValue
        bits =
      right.sourceValue
        (SymPlGH.Diagram.OrderedGadget.rotateAssignmentN steps
          (Fin.append (m := k + 1) (n := 1)
            bits ![(0 : Fin 2)])) := by
  rw [caiFuActualZeroCapAfterRotation,
    caiFuActualZeroCapLast_value,
    PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotateN]

/-- Choosing `k+1-port` rotations makes the specified original
source port the capped final port. -/
theorem caiFuRotatedZeroAssignment_selectedPort
    (k : ℕ) (port : Fin (k + 2))
    (bits : Fin (k + 1) → Fin 2) :
    (SymPlGH.Diagram.OrderedGadget.rotateAssignmentN
      (k + 1 - port.val)
      (Fin.append (m := k + 1) (n := 1)
        bits ![(0 : Fin 2)])) port = 0 := by
  let : NeZero (k + 2) := ⟨by omega⟩
  rw [SymPlGH.Diagram.OrderedGadget.rotateAssignmentN_apply]
  have hindex :
      port + Fin.ofNat (k + 2) (k + 1 - port.val) =
        Fin.last (k + 1) := by
    apply Fin.ext
    have hsteps : k + 1 - port.val < k + 2 := by omega
    have hsum : port.val + (k + 1 - port.val) = k + 1 := by omega
    simp [Fin.val_add,
      Nat.mod_eq_of_lt hsteps, hsum]
  rw [hindex]
  have hlast : Fin.last (k + 1) =
      Fin.natAdd (k + 1) (0 : Fin 1) := Fin.ext rfl
  rw [hlast, Fin.append_right]
  rfl

/-- A final zero contributes no Hamming weight. -/
theorem booleanHammingWeight_append_zero
    {n : ℕ} (bits : Fin n → Fin 2) :
    booleanHammingWeight (Fin.append bits ![(0 : Fin 2)]) =
      booleanHammingWeight bits := by
  simp [booleanHammingWeight, Fin.sum_univ_add]

end SymPlGH.Bridge
