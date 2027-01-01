module

public import SymPlGH.Bridge.ActualLabelledJuxtaposeMachine
public import SymPlGH.Diagram.CodeLabelledBoundaryRotateDependentMachine
public import SymPlGH.Diagram.OrderedGadgetRotation

/-!
# Palette metadata under boundary rotation and type-level casts

A cyclic port rotation really changes the public boundary row of a
shape. Its TM2 updates that row while carrying the supplied vertex
shore/index words unchanged. A type-level count cast changes no bytes.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- A standard-TM2 for one cyclic boundary rotation of a complete
shore/index labelled code. -/
noncomputable def paletteLabelRotateProgram :
    Program (LabelledCode (fun _ => Bool × ℕ))
      (LabelledCode (fun _ => Bool × ℕ))
      closedLabelledRawBackedBitEncoding
      closedLabelledRawBackedBitEncoding :=
  LabelledCode.rotateBoundaryDependentProgramRawBacked
    closedVertexLabelEncoding

/-- The rotation program rotates the boundary of a labelled code. -/
@[simp] theorem paletteLabelRotateProgram_run
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    paletteLabelRotateProgram.run code =
      LabelledCode.rotateBoundaryDependent code := rfl

/-- The canonical cyclic port relabelling agrees with the labelled-code
boundary rotation, including the updated numeric boundary row. -/
theorem PaletteFlagGadget.rotate_labelledCode
    {F : Type} [Field F] {d n : ℕ}
    {palette : Palette F d} {gadget : OrderedGadget F d n}
    (cert : PaletteFlagGadget palette gadget) :
    (cert.relabel (finRotate n)).labelledCode =
      LabelledCode.rotateBoundaryDependent cert.labelledCode := by
  cases gadget with
  | mk shape hcount hwell signature =>
      cases hcount
      rfl

/-- The costed rotation produces precisely the actual certificate's
new shape and its unchanged physically supplied palette labels. -/
theorem paletteLabelRotateProgram_actual_run
    {F : Type} [Field F] {d n : ℕ}
    {palette : Palette F d} {gadget : OrderedGadget F d n}
    (cert : PaletteFlagGadget palette gadget) :
    paletteLabelRotateProgram.run cert.labelledCode =
      (cert.relabel (finRotate n)).labelledCode := by
  rw [paletteLabelRotateProgram_run,
    PaletteFlagGadget.rotate_labelledCode]

end SymPlGH.Bridge
