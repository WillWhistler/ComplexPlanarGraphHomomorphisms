module

public import SymPlGH.Bridge.Group.GroupNamedChargedPassageResources
public import SymPlGH.Bridge.Palette.PaletteOppositeParallelJoinValue
public import SymPlGH.Bridge.Palette.PaletteLastFirstJoinValue
public import SymPlGH.Bridge.PaletteActual.PaletteActualBlockRotation
public import SymPlGH.Bridge.Palette.PaletteEvenFullCrossingCapValue
public import Mathlib
public import SymPlGH.Bridge.Group.GroupActualInversionTurnValue
public import SymPlGH.Bridge.PaletteActual.PaletteActualBoundaryMirrorTurnWord
public import SymPlGH.Bridge.Group.GroupRightProductFanTernaryActual
public import SymPlGH.Bridge.PaletteActual.PaletteActualCorollaAtArity
public import SymPlGH.Bridge.Palette.PaletteAdjacentGlue
public import SymPlGH.Bridge.BinaryLastJoinKernel
public import SymPlGH.Bridge.OuterPairContractionKernel
public import SymPlGH.Core.Finite.FiniteGroupCopyOuterCapStep
public import SymPlGH.Bridge.Palette.PalettePositiveTailMerge
public import SymPlGH.Core.Finite.FiniteGroupNeutralCable
public import SymPlGH.Bridge.Group.GroupNamedLeftNeutralCableReadout
public import SymPlGH.Bridge.Group.GroupActualPartialPassageRecordRotation
public import SymPlGH.Bridge.Palette.PalettePositiveNegativePositiveBundleSum
public import SymPlGH.Bridge.Palette.PalettePositiveNegativePositiveBundle
public import SymPlGH.Bridge.Group.GroupActualFirstPassageAfterReadout
public import SymPlGH.Bridge.Group.GroupActualCyclicPassageCodeState
public import SymPlGH.Bridge.Group.GroupActualPhysicalProductStep
public import SymPlGH.Bridge.Group.GroupActualPhysicalProductFoldTable
public import SymPlGH.Bridge.Group.GroupActualUnaryTailRecord

/-!
# Actual record resources from three fixed palette signatures

A right group-product fan, a left identity pin, and a left copy fan
generate the charged passage gates, a neutral-cable readout, and a
physical multiplication box. The three indices remain fixed as the
input tensor arity varies. The record circuits use actual palette
boundaries; no virtual signature is treated as a gadget.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

variable {G F : Type} [Group G] [Field F] {d : ℕ}

/-- The finite actual resources shared by unary and multiport record
circuits at cable width `k+1` and amplified copy arity `R`. -/
structure GroupNamedActualRecordCore
    (palette : Palette F d) (basis : G ≃ Domain d)
    (k R : ℕ) where
  charged : ActualChargedPassageResources palette basis k R
  readout : PaletteFormalBoundary palette
    (positiveTailMergedWord (k+1))
  readout_table :
    ∀ (head : Fin ((k+1)+1) → Domain d) (out : Domain d),
      readout.sourceValue (Fin.snoc head out) =
        if LeftNeutralCableCondition basis (k+1) head out
        then (1 : F) else 0
  box : PaletteFormalBoundary palette productBoxWord
  box_table :
    ∀ x y z : Domain d,
      box.sourceValue ![x,y,z] =
        if basis.symm z = basis.symm x * basis.symm y
        then (1 : F) else 0

variable [Fintype G]

end SymPlGH.Bridge
