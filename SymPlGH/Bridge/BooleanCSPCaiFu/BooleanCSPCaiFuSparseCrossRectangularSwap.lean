module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57SparseCrossDirect
public import SymPlGH.Bridge.Group.GroupCopyMarkedPowerEffect
public import SymPlGH.Bridge.PaletteActual.PaletteActualMarkedJointCouponFiniteTypeFlatness
public import SymPlGH.Bridge.Group.GroupCopyScaledMarkDiagonal
public import SymPlGH.Core.AlgebraicPowerSumRigidity
public import SymPlGH.Bridge.Palette.PaletteOperatorTrace
public import SymPlGH.Diagram.OrderedGadgetProjectiveFrame
public import SymPlGH.Bridge.PaletteActual.PaletteActualBoundaryMirrorTurnCycle
public import SymPlGH.Bridge.PaletteActual.PaletteActualCorollaAtArity
public import SymPlGH.Bridge.Group.GroupCopyCableTensorPower
public import SymPlGH.Bridge.Group.GroupCopyMarkDiagonalActual
public import SymPlGH.Core.Finite.FinitePowerTableCalibration
public import SymPlGH.Bridge.OuterPairContractionKernel
public import SymPlGH.Bridge.Palette.PaletteLastFirstPositiveNegativeJoin
public import SymPlGH.Bridge.Palette.PaletteOppositeParallelJoinValue
public import SymPlGH.Bridge.Palette.PaletteLastFirstJoinValue
public import SymPlGH.Bridge.PaletteActual.PaletteActualBlockRotation
public import SymPlGH.Bridge.Palette.PaletteEvenFullCrossingCapValue
public import Mathlib
public import SymPlGH.Bridge.Group.GroupActualInversionTurnValue
public import SymPlGH.Bridge.PaletteActual.PaletteActualBoundaryMirrorTurnWord
public import SymPlGH.Bridge.Group.GroupRightProductFanTernaryActual
public import SymPlGH.Bridge.Palette.PaletteAdjacentGlue
public import SymPlGH.Bridge.BinaryLastJoinKernel
public import SymPlGH.Core.Finite.FiniteGroupCopyOuterCapStep
public import SymPlGH.Bridge.Palette.PalettePositiveTailMerge
public import SymPlGH.Core.Finite.FiniteGroupNeutralCable
public import SymPlGH.Bridge.Group.GroupNamedLeftNeutralCableReadout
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
public import SymPlGH.Bridge.PaletteActual.PaletteActualSwapWordProgram

/-!
# The sparse crossing as an actual rectangular swap

Two unit left equality collars turn two right boundary legs into left
legs. Four cyclic boundary rotations restore the original port order,
so the resulting standard-shore rectangular gadget has the same tensor
as the original four-right crossing.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

variable {K : Type} [Field K] {palette : Palette K 2}

private theorem firstWord :
    Fin.snoc (Fin.init (fun _ : Fin 4 => false))
      (!(fun _ : Fin 4 => false) (Fin.last 3)) =
      ![false, false, false, true] := by
  funext port
  fin_cases port <;> decide

private theorem rotatedWord :
    rotateBoundaryColour ![false, false, false, true] =
      ![true, false, false, false] := by
  funext port
  fin_cases port <;> decide

private theorem secondWord :
    Fin.snoc (Fin.init ![true, false, false, false])
      (!((![true, false, false, false] : Fin 4 → Bool) (Fin.last 3))) =
      ![true, false, false, true] := by
  funext port
  fin_cases port <;> decide

private theorem finalWord :
    rotateBoundaryColour
      (rotateBoundaryColour
        (rotateBoundaryColour ![true, false, false, true])) =
      PaletteFlagGadget.standardColour 2 2 := by
  funext port
  fin_cases port <;> decide

end SymPlGH.Bridge
