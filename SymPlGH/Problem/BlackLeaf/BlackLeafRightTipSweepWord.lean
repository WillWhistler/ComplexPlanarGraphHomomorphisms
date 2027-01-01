module

public import SymPlGH.Problem.BlackLeaf.BlackLeafRightTipPassage
public import SymPlGH.Problem.Native.NativeWirePairProgram

/-!
# Write the original signed word of a swept right tip

One encounter uses the original opposite-fringe handle and its
genuine mate. The transported tip word joins the three intervals
in the same order as the paid decoder.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry

abbrev N_blackLeafRightTipSweepWord := natBitEncoding
abbrev W_blackLeafRightTipSweepWord := addressedWordBits
abbrev Pair_blackLeafRightTipSweepWord := prodBitEncoding N_blackLeafRightTipSweepWord N_blackLeafRightTipSweepWord
abbrev State_blackLeafRightTipSweepWord := groupedWordStateBits
abbrev Input_blackLeafRightTipSweepWord := prodBitEncoding State_blackLeafRightTipSweepWord N_blackLeafRightTipSweepWord
abbrev Roots_blackLeafRightTipSweepWord := listBitEncoding N_blackLeafRightTipSweepWord

/-- Bend the original opposite-fringe packet around the old
tip input, using the same indexed interchange as the host replay. -/
def rightTipAcrossFringeProgram : Program (GroupedWordState × ℕ) GroupedWordState Input_blackLeafRightTipSweepWord State_blackLeafRightTipSweepWord := by
  let input := projectFirst State_blackLeafRightTipSweepWord N_blackLeafRightTipSweepWord
  let words := (projectFirst W_blackLeafRightTipSweepWord N_blackLeafRightTipSweepWord).comp input
  let tip := (projectSecond W_blackLeafRightTipSweepWord N_blackLeafRightTipSweepWord).comp input
  let left := projectSecond State_blackLeafRightTipSweepWord N_blackLeafRightTipSweepWord
  let wire := nativeWirePairProgram.comp (words.fanout left)
  let written := (projectFirst W_blackLeafRightTipSweepWord Pair_blackLeafRightTipSweepWord).comp wire
  let backward := (projectSecond N_blackLeafRightTipSweepWord N_blackLeafRightTipSweepWord).comp ((projectSecond W_blackLeafRightTipSweepWord Pair_blackLeafRightTipSweepWord).comp wire)
  let addresses := (consFramedList N_blackLeafRightTipSweepWord).comp (tip.fanout ((singletonFramedList N_blackLeafRightTipSweepWord).comp backward))
  let swap := fringeWordReplayStep.comp
    ((written.fanout addresses).fanout (constant Input_blackLeafRightTipSweepWord Pair_blackLeafRightTipSweepWord (0,1)))
  let active := (projectFirst W_blackLeafRightTipSweepWord Roots_blackLeafRightTipSweepWord).comp swap
  let roots := (projectSecond W_blackLeafRightTipSweepWord Roots_blackLeafRightTipSweepWord).comp swap
  exact active.fanout ((selectFramedListGetD N_blackLeafRightTipSweepWord 0).comp ((constant Input_blackLeafRightTipSweepWord N_blackLeafRightTipSweepWord 0).fanout roots))

attribute [local irreducible] nativeWirePairProgram fringeWordReplayStep rightTipAcrossFringeProgram

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (letter : ℕ → NativeSourceOneSegment sources one)

local notation "Left" => NativeHostFringeAt (sources := sources) (one := one) L
local notation "Right" => NativeHostFringeAt (sources := sources) (one := one) V

end SymPlGH.Record
