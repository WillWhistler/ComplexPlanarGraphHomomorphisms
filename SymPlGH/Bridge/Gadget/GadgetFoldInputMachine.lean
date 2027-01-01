module

public import SymPlGH.Bridge.Gadget.GadgetFactorFoldInvariant

/-!
# Compile the complete gadget-fold input word

From one encoded positive closed host, finite product routing builds the
initial state with that host as both immutable anchor and current host,
adds an empty factor list, and attaches the physically filtered foreign
marker driver. This is the complete public input word for the threaded
fold host once its intermediate-state size envelope is proved.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Encoding

variable {d : ℕ} (P : Presentation d)
variable (newLeft newRight : List (Statement.Signature P.K d))

noncomputable abbrev GadgetFoldInputMachine.positiveEncoding :=
  positiveClosedPaletteHostBitEncoding P newLeft newRight
open GadgetFoldInputMachine

noncomputable abbrev GadgetFoldInputMachine.closedEncoding :=
  closedPalettePlaneCodeBitEncoding
    (P.palette.extend newLeft newRight)

noncomputable abbrev GadgetFoldInputMachine.anchoredEncoding :=
  prodBitEncoding
    (positiveEncoding P newLeft newRight)
    (closedEncoding P newLeft newRight)

noncomputable def GadgetFoldInputMachine.positiveHostCodeProgram :
    Program (PositiveClosedPaletteHost P newLeft newRight)
      (Diagram.LabelledCode (fun _ => Bool × ℕ))
      (positiveEncoding P newLeft newRight)
      closedLabelledRawBackedBitEncoding where
  run input := input.val.code
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := fun input :
        PositiveClosedPaletteHost P newLeft newRight =>
          input.val.code)
      (function := fun input :
        PositiveClosedPaletteHost P newLeft newRight =>
          input.val.code)
      (raw := (Program.identity
        closedLabelledRawBackedBitEncoding).outputSize)
    · intro input
      rfl
    · intro input
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input :
        PositiveClosedPaletteHost P newLeft newRight =>
          input.val.code)
      (function := fun input :
        PositiveClosedPaletteHost P newLeft newRight =>
          input.val.code)
      (raw := (Program.identity
        closedLabelledRawBackedBitEncoding).polytime)
    · intro input
      rfl
    · intro input
      rfl

noncomputable def positiveHostClosedProgram :
    Program (PositiveClosedPaletteHost P newLeft newRight)
      (ClosedPalettePlaneCode
        (P.palette.extend newLeft newRight))
      (positiveEncoding P newLeft newRight)
      (closedEncoding P newLeft newRight) where
  run := Subtype.val
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := Subtype.val)
      (function := Subtype.val)
      (raw := (Program.identity
        (closedEncoding P newLeft newRight)).outputSize)
    · intro input
      rfl
    · intro input
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := Subtype.val)
      (function := Subtype.val)
      (raw := (Program.identity
        (closedEncoding P newLeft newRight)).polytime)
    · intro input
      rfl
    · intro input
      rfl

noncomputable def initialAnchoredProgram :
    Program (PositiveClosedPaletteHost P newLeft newRight)
      (AnchoredHost P newLeft newRight)
      (positiveEncoding P newLeft newRight)
      (anchoredEncoding P newLeft newRight) :=
  (Program.identity
    (positiveEncoding P newLeft newRight)).fanout
    (positiveHostClosedProgram P newLeft newRight)

noncomputable def initialFactorStateProgram :
    Program (PositiveClosedPaletteHost P newLeft newRight)
      (GuardedFactorState P newLeft newRight)
      (positiveEncoding P newLeft newRight)
      (guardedFactorStateBitEncoding P newLeft newRight) :=
  (initialAnchoredProgram P newLeft newRight).fanout
    (constant
      (positiveEncoding P newLeft newRight)
      (listBitEncoding (valueBitEncoding P)) [])

noncomputable def markerFromPositiveProgram :
    Program (PositiveClosedPaletteHost P newLeft newRight)
      (List Unit)
      (positiveEncoding P newLeft newRight)
      (listBitEncoding unitBitEncoding) :=
  (foreignMarkerProgram P.palette).comp
    (positiveHostCodeProgram P newLeft newRight)

/-- A standard polynomial-time TM2 assembles the initial threaded state
and its exact physically framed driver from the sole positive-host word. -/
noncomputable def positiveFactorFoldInputProgram :
    Program (PositiveClosedPaletteHost P newLeft newRight)
      (GuardedFactorState P newLeft newRight × List Unit)
      (positiveEncoding P newLeft newRight)
      (prodBitEncoding
        (guardedFactorStateBitEncoding P newLeft newRight)
        (listBitEncoding unitBitEncoding)) :=
  (initialFactorStateProgram P newLeft newRight).fanout
    (markerFromPositiveProgram P newLeft newRight)

/-- The fold input program pairs the initial state with the foreign markers. -/
@[simp]
theorem positiveFactorFoldInputProgram_run
    (input : PositiveClosedPaletteHost P newLeft newRight) :
    (positiveFactorFoldInputProgram P newLeft newRight).run input =
      (((input, input.val), []),
        (foreignMarkerProgram P.palette).run input.val.code) := by
  rfl

/-- The compiled input denotes exactly the semantic fixed-length fold
for which the final code and the correction equation hold. -/
theorem positiveFactorFoldInput_semantics
    (family : FixedPaletteSubstitution P newLeft newRight)
    (input : PositiveClosedPaletteHost P newLeft newRight) :
    stateAfter
        (guardedFactorStepProgram
          P newLeft newRight family).run
        ((positiveFactorFoldInputProgram
          P newLeft newRight).run input).1
        ((positiveFactorFoldInputProgram
          P newLeft newRight).run input).2 =
      positiveFactorFoldOutput
        P newLeft newRight family input := by
  rw [positiveFactorFoldInputProgram_run]
  exact (positiveFactorFoldOutput_eq_foreignMarkerDriver
    P newLeft newRight family input).symm

end SymPlGH.Bridge
