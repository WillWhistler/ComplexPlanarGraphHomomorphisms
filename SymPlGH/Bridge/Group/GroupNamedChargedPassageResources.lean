module

public import SymPlGH.Bridge.Group.GroupChargedPassagePhysicalBends
public import SymPlGH.Bridge.Palette.PaletteChargedPassageBends
public import SymPlGH.Bridge.Palette.PaletteLastCableCoordinateBend
public import SymPlGH.Bridge.Palette.PaletteMixedLastCableCoordinateBendValue
public import SymPlGH.Bridge.Palette.PaletteThreeFanHubClosed
public import SymPlGH.Bridge.Palette.PaletteTwoFanHub
public import SymPlGH.Bridge.Palette.PaletteFourFanHub
public import SymPlGH.Bridge.Palette.PaletteHubFanAttachValue
public import SymPlGH.Bridge.Palette.PaletteOppositeParallelBundleDelta
public import SymPlGH.Bridge.Group.GroupRightProductFanIdentityPinLast
public import SymPlGH.Core.Finite.FiniteGroupStarFanBlock
public import SymPlGH.Core.Finite.FiniteGroupNeutralCable
public import Mathlib
public import SymPlGH.Core.Finite.FiniteGroupCopyOuterCapStep
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic
public import SymPlGH.Bridge.PaletteActual.PaletteActualBlockRotation
public import SymPlGH.Bridge.Palette.PaletteOppositeParallelBundle
public import SymPlGH.Bridge.Palette.PaletteBoundaryItemCount

public import SymPlGH.Bridge.Palette.PaletteOppositeParallelJoinValue
public import SymPlGH.Bridge.Palette.PaletteLastFirstJoinValue
public import SymPlGH.Bridge.Palette.PaletteEvenFullCrossingCapValue
public import SymPlGH.Bridge.Group.GroupActualInversionTurnValue
public import SymPlGH.Bridge.PaletteActual.PaletteActualBoundaryMirrorTurnWord
public import SymPlGH.Bridge.Group.GroupRightProductFanTernaryActual
public import SymPlGH.Bridge.PaletteActual.PaletteActualCorollaAtArity
public import SymPlGH.Bridge.Group.GroupRightProductFanAllArities
public import SymPlGH.Bridge.OuterPairContractionKernel
public import SymPlGH.Bridge.Palette.PaletteLastFirstPositiveNegativeJoin
public import SymPlGH.Bridge.Palette.PaletteAdjacentGlue
public import SymPlGH.Bridge.BinaryLastJoinKernel
public import SymPlGH.Bridge.Palette.PalettePositiveTailMerge
public import SymPlGH.Bridge.Group.GroupNamedLeftNeutralCableReadout
public import SymPlGH.Bridge.Group.GroupActualInversionTurnCycle
public import SymPlGH.Bridge.Palette.PaletteOnePortInversionTurn

/-!
# Named physical resources for charged passage gates

One named copy fan, right product fan and identity pin supply the
hub, input cap, two product fans, coordinate cup and inverse cup of
both physical charge gates. All resources are actual planar boundaries.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

variable {G F : Type} [Group G] [Field F] {d : ℕ}

/-- The seven actual boundaries shared by the right and mirror
charged-passage circuits, with their full basis-value tables. -/
structure ActualChargedPassageResources
    (palette : Palette F d) (basis : G ≃ Domain d)
    (n R : ℕ) where
  hubRight : PaletteFormalBoundary palette
    (fun _ : Fin (((0+(R-(n+1)-1))+1)+(n+1)) => true)
  hubLeft : PaletteFormalBoundary palette
    (fun _ : Fin (((0+1)+(R-(n+1)-1))+(n+1)) => true)
  cap : PaletteFormalBoundary palette
    (fun _ : Fin ((n+1)+(n+1)) => false)
  fanNorth : PaletteFormalBoundary palette
    (fun _ : Fin ((n+1)+1) => false)
  fanEast : PaletteFormalBoundary palette
    (fun _ : Fin (2+(R-(n+1)-1)) => false)
  coordinateCup : PaletteFormalBoundary palette
    (fun _ : Fin ((n+1)+(n+1)) => true)
  inverseCup : PaletteFormalBoundary palette
    (fun _ : Fin (1+1) => true)
  hubRight_table : hubRight.sourceValue =
    constantCopyBoundary (F := F)
      (((0+(R-(n+1)-1))+1)+(n+1))
  hubLeft_table : hubLeft.sourceValue =
    constantCopyBoundary (F := F)
      (((0+1)+(R-(n+1)-1))+(n+1))
  cap_table : ∀ assignment, cap.sourceValue assignment =
    constantCopyBoundary (F := F) ((n+1)+(n+1)) assignment
  fanNorth_table : ∀ assignment, fanNorth.sourceValue assignment =
    groupRightProductFanTable basis ((n+1)+1) assignment
  fanEast_table : ∀ assignment, fanEast.sourceValue assignment =
    groupRightProductFanTable basis
      (2+(R-(n+1)-1)) assignment
  coordinateCup_table : ∀ assignment,
    coordinateCup.sourceValue assignment =
      constantCopyBoundary (F := F) ((n+1)+(n+1)) assignment
  inverseCup_table : ∀ x output : Domain d,
    inverseCup.sourceValue (Fin.cons x ![output]) =
      if basis.symm output * basis.symm x = 1
      then 1 else 0

namespace ActualChargedPassageResources

/-- The left charge gate of the resources. -/
def leftGate {palette : Palette F d} {basis : G ≃ Domain d}
    {n R : ℕ}
    (resources : ActualChargedPassageResources palette basis n R) :
    PaletteFormalBoundary palette
      (oppositeParallelWord ((n+1)+1) ((n+1)+1)) :=
  cappedLeftChargeGate palette n R resources.hubLeft
    resources.cap resources.fanEast resources.fanNorth
    resources.coordinateCup resources.inverseCup

end ActualChargedPassageResources

variable [Fintype G]

end SymPlGH.Bridge
