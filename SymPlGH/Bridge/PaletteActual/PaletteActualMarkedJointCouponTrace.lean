module

public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedLabelWord
public import SymPlGH.Bridge.PaletteActual.PaletteActualBinaryPowerTrace
public import SymPlGH.Bridge.Palette.PaletteAdjacentGlue
public import SymPlGH.Bridge.Palette.PaletteAdjacentContextOpeningLast
public import SymPlGH.Bridge.Palette.PaletteRectangularHorizontal
public import SymPlGH.Core.AlgebraicPowerSumRigidity
public import SymPlGH.Bridge.Palette.PaletteOperatorTrace
public import SymPlGH.Diagram.OrderedGadgetProjectiveFrame
public import SymPlGH.Bridge.Group.GroupCopyScaledMarkDiagonal
public import SymPlGH.Bridge.PaletteActual.PaletteActualBoundaryMirrorTurnCycle
public import SymPlGH.Bridge.PaletteActual.PaletteActualCorollaAtArity
public import SymPlGH.Bridge.Group.GroupCopyCableTensorPower
public import SymPlGH.Bridge.Group.GroupCopyMarkDiagonalActual
public import SymPlGH.Bridge.Palette.PaletteFormalBoundary
public import SymPlGH.Core.Matrix.MatrixRegularExteriorPower
public import SymPlGH.Core.Matrix.MatrixRationalKernelModel
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import SymPlGH.Core.EvenMatrixPolynomialClosure
public import SymPlGH.Core.Matrix.MatrixPolynomialUnitLocus
public import SymPlGH.Bridge.Palette.PaletteProjectiveFrame
public import SymPlGH.Core.PositiveMatrixWordClosure
public import SymPlGH.Reduction.Basic
public import SymPlGH.Bridge.Compact.CompactCanonicalGeneratedTargetProgram
public import SymPlGH.Bridge.Compact.CompactCanonicalFullBuilderProgram
public import SymPlGH.Core.Finite.FiniteHadamardPowers
public import SymPlGH.Problem.NumberFieldRoots
public import SymPlGH.Bridge.Palette.PaletteTaggedCyclicFlatRecord
public import SymPlGH.Core.Finite.FiniteRootOfUnityNumberField
public import SymPlGH.Core.NumberFieldPositiveMatrixTracePump
public import SymPlGH.Bridge.PaletteActual.PaletteActualSquarePowerTrace
public import SymPlGH.Bridge.PaletteActual.PaletteActualSquareWordProgram
public import SymPlGH.Diagram.OrderedGadgetTraceAllMachine
public import SymPlGH.Complexity.Structured.UnaryRange

/-!
# Actual joint coupon and its paid cyclic traces

The paid cable-copy, mark, and one-wire resources give one width-two
joint coupon. Its operator has an exact tag-dependent corner expansion.
The same physical coupon can be printed and cyclically closed at every
unary exponent. This does not assert that the general residual/Gaussian
current chart has these actual resources.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped Matrix Classical BigOperators

variable {K : Type} [Field K] {d width : ℕ}
variable {palette : Palette K d}

/-- A single fixed actual square gadget is a one-letter physical word
alphabet. This is source-paid only when the exponent is unary. -/
def actualSquareUnitWordResources
    (gadget : OrderedGadget K d (width + width))
    (hactual : gadget ∈
      (paletteRectangularGadgetClass palette).allowed width width) :
    ActualSquareWordResources palette width Unit where
  generator _ := ⟨gadget, hactual⟩

/-- The word of `m` unit letters is the `m`-th power gadget. -/
theorem actualSquareUnitWord_replicate
    (gadget : OrderedGadget K d (width + width))
    (hactual : gadget ∈
      (paletteRectangularGadgetClass palette).allowed width width)
    (m : ℕ) :
    ((actualSquareUnitWordResources gadget hactual).word
      (List.replicate m ())).val =
        actualSquarePowerGadget gadget m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      change
        (((actualSquareUnitWordResources gadget hactual).word
          (List.replicate m ())).val).rectangularVerticalCompose gadget =
          (actualSquarePowerGadget gadget m).rectangularVerticalCompose gadget
      rw [ih]

/-- The standard TM2 prints the complete raw-backed code for the
physical cyclic trace. The unary exponent pays for all copies. -/
noncomputable def actualSquareClosedPowerTraceProgram
    (gadget : OrderedGadget K d (width + width))
    (hactual : gadget ∈
      (paletteRectangularGadgetClass palette).allowed width width)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature K d arity)) :
    Program ℕ (OrderedGadget K d 0)
      unaryNatBitEncoding (rawBackedBitEncoding signatureEncoding) :=
  (traceAllProgramRawBacked signatureEncoding width).comp
    ((actualSquareWordProgram
      (actualSquareUnitWordResources gadget hactual)
      unitBitEncoding signatureEncoding).comp unaryMarkers)

/-- The closed power trace program computes the closed trace of the `m`-th power. -/
@[simp] theorem actualSquareClosedPowerTraceProgram_run
    (gadget : OrderedGadget K d (width + width))
    (hactual : gadget ∈
      (paletteRectangularGadgetClass palette).allowed width width)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature K d arity))
    (m : ℕ) :
    (actualSquareClosedPowerTraceProgram gadget hactual
      signatureEncoding).run m = actualSquareClosedPowerTrace gadget m := by
  simp only [actualSquareClosedPowerTraceProgram, Program.comp_run,
    traceAllProgramRawBacked_run, actualSquareWordProgram_run, unaryMarkers]
  rw [actualSquareUnitWord_replicate gadget hactual m]
  rfl

end SymPlGH.Bridge
