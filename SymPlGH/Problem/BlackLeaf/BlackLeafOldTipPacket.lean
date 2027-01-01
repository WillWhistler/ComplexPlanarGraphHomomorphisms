module

public import SymPlGH.Problem.BlackLeaf.BlackLeafNumberedTipPacket

/-!
# Number the old decoder of the detached tip

Keep the original tip numeral and group its printed earlier
fringes before bringing the host decoder to its counit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source.MapCode SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry

abbrev N_blackLeafOldTipPacket := natBitEncoding
abbrev Names_blackLeafOldTipPacket := listBitEncoding N_blackLeafOldTipPacket
abbrev Words_blackLeafOldTipPacket := listBitEncoding (listBitEncoding physicalRootPortBits)
abbrev BlackLeafOldTipPacket.Step := fieldedCheckerboardStepBits
open BlackLeafOldTipPacket
abbrev Group_blackLeafOldTipPacket := prodBitEncoding groupedWordStateBits Names_blackLeafOldTipPacket
abbrev BlackLeafOldTipPacket.Move := prodBitEncoding Step Words_blackLeafOldTipPacket
abbrev Input_blackLeafOldTipPacket := prodBitEncoding Group_blackLeafOldTipPacket Move

/-- The input of the old tip packet. -/
abbrev BlackLeafOldTipInput := (GroupedWordState × List ℕ) × (FieldedCheckerboardStep × List (List DecoratedRootSlot))

/-- The real retiring tip and its original old contacts give
a separate paid input to the whole-tip transport. -/
def blackLeafOldTipWordProgram : Program BlackLeafOldTipInput BlackLeafNumberedTip Input_blackLeafOldTipPacket blackLeafNumberedTipBits := by
  let group := projectFirst Group_blackLeafOldTipPacket Move
  let move := projectSecond Group_blackLeafOldTipPacket Move
  let step := (projectFirst Step Words_blackLeafOldTipPacket).comp move
  let printed := blackLeafStepBasePortsProgram.comp step
  let owner := (projectFirst N_blackLeafOldTipPacket (prodBitEncoding N_blackLeafOldTipPacket N_blackLeafOldTipPacket)).comp printed
  let visits := blackLeafStepOldFringesProgram.comp move
  let names := (mapFramedList (projectSecond boolBitEncoding N_blackLeafOldTipPacket)).comp visits
  let state := (projectFirst groupedWordStateBits Names_blackLeafOldTipPacket).comp group
  let directory := (projectSecond groupedWordStateBits Names_blackLeafOldTipPacket).comp group
  exact owner.fanout (groupedFringeWordProgram.comp (state.fanout (directory.fanout names)))

attribute [local irreducible] blackLeafOldTipWordProgram blackLeafStepOldFringesProgram blackLeafStepBasePortsProgram

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (letter : ℕ → NativeSourceOneSegment sources one)

local notation "Entry" => NativeFringeEntry sources one V
local notation "tape" => NativeSourceOneSegment.tape L V letter

end SymPlGH.Record
