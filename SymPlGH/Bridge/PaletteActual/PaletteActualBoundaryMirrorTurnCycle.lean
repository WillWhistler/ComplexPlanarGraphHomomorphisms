module

public import SymPlGH.Bridge.PaletteActual.PaletteActualBoundaryMirrorLastCollar
public import SymPlGH.Bridge.Palette.PaletteFormalBoundaryRotateN

/-!
# Iterating physical last-port turns around a boundary

An actual unit equality cap on each shore lets us turn the last port
of any mixed boundary and rotate the result. Every step is an actual
planar gadget operation. The following iteration records the exact
tensor rotation at every step and after one complete turn.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram.OrderedGadget

variable {d : ℕ} {F : Type} [Field F]

/-- Genuine palette equality caps for both possible boundary shores.
Their values are unit-weight coordinate equality, not merely scalar
multiples. -/
structure ActualEqualityCaps (palette : Palette F d) where
  cap : (side : Bool) → PaletteFormalBoundary palette
    (fun _ : Fin 2 => !side)
  value : ∀ side, (cap side).sourceValue =
    fun assignment : Fin 2 → Domain d =>
      if assignment 0 = assignment 1 then 1 else 0

/-- An actual diagram together with its exact mixed boundary word. -/
structure ActualWordBoundary (palette : Palette F d) (width : ℕ) where
  word : Fin width → Bool
  diagram : PaletteFormalBoundary palette word

/-- One physical step flips the final shore and moves that port to
the first position by cyclic boundary rotation. -/
noncomputable def ActualWordBoundary.turnRotate
    {palette : Palette F d} {n : ℕ}
    (caps : ActualEqualityCaps palette)
    (boundary : ActualWordBoundary palette (n + 2)) :
    ActualWordBoundary palette (n + 2) :=
  ⟨rotateBoundaryColour
      (Fin.snoc (Fin.init boundary.word)
        (!boundary.word (Fin.last (n + 1)))),
    (boundary.diagram.turnLastByCap
      (caps.cap (boundary.word (Fin.last (n + 1))))).rotate⟩

/-- The numerical effect of one actual turn-and-rotate step is just
the ordinary cyclic tensor permutation. -/
theorem ActualWordBoundary.sourceValue_turnRotate
    {palette : Palette F d} {n : ℕ}
    (caps : ActualEqualityCaps palette)
    (boundary : ActualWordBoundary palette (n + 2)) :
    (boundary.turnRotate caps).diagram.sourceValue =
      rotateBoundaryTensorLinear (n + 2)
        boundary.diagram.sourceValue := by
  rw [ActualWordBoundary.turnRotate,
    PaletteFormalBoundary.sourceValue_rotate,
    PaletteFormalBoundary.sourceValue_turnLastByEqualityCap]
  exact caps.value (boundary.word (Fin.last (n + 1)))

/-- Repeat the physical operation, retaining a genuine actual
diagram and its exact changing boundary word at every stage. -/
noncomputable def ActualWordBoundary.turnRotateN
    {palette : Palette F d} {n : ℕ}
    (caps : ActualEqualityCaps palette) (steps : ℕ)
    (boundary : ActualWordBoundary palette (n + 2)) :
    ActualWordBoundary palette (n + 2) :=
  ((fun b => b.turnRotate caps)^[steps]) boundary

/-- Exact numerical tensor after any finite number of physical
turn-and-rotate steps. -/
theorem ActualWordBoundary.sourceValue_turnRotateN
    {palette : Palette F d} {n : ℕ}
    (caps : ActualEqualityCaps palette) (steps : ℕ)
    (boundary : ActualWordBoundary palette (n + 2)) :
    (boundary.turnRotateN caps steps).diagram.sourceValue =
      ((fun tensor => rotateBoundaryTensorLinear (F := F) (d := d)
        (n + 2) tensor)^[steps]) boundary.diagram.sourceValue := by
  induction steps generalizing boundary with
  | zero => rfl
  | succ steps ih =>
      change (((fun b => b.turnRotate caps)^[steps])
          (boundary.turnRotate caps)).diagram.sourceValue = _
      have h := ih (boundary.turnRotate caps)
      change (((fun b => b.turnRotate caps)^[steps])
        (boundary.turnRotate caps)).diagram.sourceValue = _ at h
      rw [h, boundary.sourceValue_turnRotate caps]
      rw [Function.iterate_succ_apply]

/-- A full physical turn restores the original tensor exactly. The
word at this point is still given by the explicit finite turn cycle;
identifying it with pointwise shore negation is a separate index law. -/
theorem ActualWordBoundary.sourceValue_turnRotateN_full
    {palette : Palette F d} {n : ℕ}
    (caps : ActualEqualityCaps palette)
    (boundary : ActualWordBoundary palette (n + 2)) :
    (boundary.turnRotateN caps (n + 2)).diagram.sourceValue =
      boundary.diagram.sourceValue := by
  rw [boundary.sourceValue_turnRotateN caps]
  exact rotateBoundaryTensor_iterate_width (F := F) (d := d)
    (n + 2) boundary.diagram.sourceValue

/-- The same physical caps when their values are only known up to
explicit nonzero scalars. Nothing here makes scalar inverses actual. -/
structure ActualScaledEqualityCaps (palette : Palette F d) where
  cap : (side : Bool) → PaletteFormalBoundary palette
    (fun _ : Fin 2 => !side)
  scalar : Bool → F
  scalar_ne_zero : ∀ side, scalar side ≠ 0
  value : ∀ side, (cap side).sourceValue =
    fun assignment : Fin 2 → Domain d =>
      if assignment 0 = assignment 1 then scalar side else 0

end SymPlGH.Bridge
