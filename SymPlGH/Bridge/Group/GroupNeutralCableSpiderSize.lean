module

public import SymPlGH.Bridge.Palette.PaletteBoundaryItemCount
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
public import SymPlGH.Bridge.PaletteActual.PaletteActualCorollaAtArity
public import SymPlGH.Bridge.Palette.PaletteAdjacentGlue
public import SymPlGH.Bridge.BinaryLastJoinKernel
public import SymPlGH.Core.Finite.FiniteGroupCopyOuterCapStep
public import SymPlGH.Bridge.Palette.PalettePositiveTailMerge
public import SymPlGH.Core.Finite.FiniteGroupNeutralCable
public import SymPlGH.Bridge.Group.GroupNamedLeftNeutralCableReadout
/-!
# Linear physical size of neutral-cable spiders

Each series step adds one fixed readout gadget and closes one pair of
ports. The exterior trace closes one more pair. Consequently, the
spider's ordered-gadget item count is at most the number of readouts
times the item count of a single readout.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F] {d : ℕ}

/-- A bound on the item count of the positive-negative join. -/
theorem lastFirstPositiveNegativeJoin_itemCount_le
    {a b : ℕ} (ha : 0 < a)
    (palette : Palette F d)
    (headWord : Fin a → Bool) (suffix : Fin b → Bool)
    (first : PaletteFormalBoundary palette (Fin.snoc headWord true))
    (second : PaletteFormalBoundary palette (Fin.cons false suffix)) :
    (lastFirstPositiveNegativeJoin ha palette headWord suffix
      first second).gadget.itemCount ≤
        first.gadget.itemCount + second.gadget.itemCount := by
  unfold lastFirstPositiveNegativeJoin
  rw [PaletteFormalBoundary.itemCount_relabelColour]
  apply le_trans
    (PaletteFormalBoundary.itemCount_closeMiddleCanonical_le _ _ _)
  simp only [PaletteFormalBoundary.itemCount_relabelColour,
    PaletteFormalBoundary.itemCount_castPortCount,
    PaletteFormalBoundary.itemCount_juxtapose]
  rfl

end SymPlGH.Bridge
