module

public import SymPlGH.Problem.BlackLeaf.BlackLeafRightTipSweepWord
public import SymPlGH.Core.Native.NativeWordAddressedTraceProgram

/-!
# Tape of opposite-fringe visits for a detached right tip

The ordered visit list contains addressed left packets. The right
tip keeps its old input through each paid mate placement. The
tape grows by four word rows for each original visit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry

abbrev N_blackLeafRightTipSweepTape := natBitEncoding
private abbrev W := addressedWordBits
abbrev BlackLeafRightTipSweepTape.Names := listBitEncoding N_blackLeafRightTipSweepTape
open BlackLeafRightTipSweepTape
abbrev State_blackLeafRightTipSweepTape := groupedWordStateBits
private abbrev Name := optionBitEncoding (prodBitEncoding N_blackLeafRightTipSweepTape boolBitEncoding)

attribute [local irreducible] rightTipAcrossFringeProgram nativeWirePairProgram fringeWordReplayStep

/-- The bound is on the word table, whose size grows linearly
in the number of visits. Its names remain those of the input. -/
def rightTipSweepTapeProgram :
    Program (GroupedWordState × List ℕ) GroupedWordState groupedWordInputBits State_blackLeafRightTipSweepTape :=
  let budget := physicalMonomialBudget groupedWordInputBits 1024 2
  let initial := projectFirst State_blackLeafRightTipSweepTape Names
  let visits := projectSecond State_blackLeafRightTipSweepTape Names
  let fold := cappedThreadFold State_blackLeafRightTipSweepTape N_blackLeafRightTipSweepTape rightTipAcrossFringeProgram ([],0)
  (projectSecond unaryNatBitEncoding State_blackLeafRightTipSweepTape).comp (fold.comp ((budget.fanout initial).fanout visits))

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (letter : ℕ → NativeSourceOneSegment sources one)

local notation "Left" => NativeHostFringeAt (sources := sources) (one := one) L
local notation "Right" => NativeHostFringeAt (sources := sources) (one := one) V

/-- One original addressed left leaf and its two occupied
coordinates before and after the indicated right crossing. -/
structure RightTipSweepVisit where
  address : ℕ
  left : Left
  nextInput : left.entry.Index

local notation "Visit" => RightTipSweepVisit L
local notation "carry" => NativeHostFringeAt.rightTipAcrossFringe L V
local notation "tape" => NativeSourceOneSegment.tape L V letter

end SymPlGH.Record
