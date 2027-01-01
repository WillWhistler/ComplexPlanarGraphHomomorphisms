module

public import SymPlGH.Problem.BlackBigon.BlackBigonStackReplay
public import SymPlGH.Problem.Native.NativeFringePacketReplay

/-!
# The original members of the selected retiring host group

The paid stack uses the emitted sort state and its post-sort word
directory. Reading the selected shore returns the original fringe
numerals and the whole placed word at each one.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry MarkedOwnerCut

abbrev N_blackLeafHostGroupMembers := natBitEncoding
abbrev B_blackLeafHostGroupMembers := boolBitEncoding
abbrev Names_blackLeafHostGroupMembers := listBitEncoding N_blackLeafHostGroupMembers
abbrev Pair_blackLeafHostGroupMembers := prodBitEncoding N_blackLeafHostGroupMembers N_blackLeafHostGroupMembers
abbrev BlackLeafHostGroupMembers.Members := listBitEncoding Pair_blackLeafHostGroupMembers
open BlackLeafHostGroupMembers
abbrev Input_blackLeafHostGroupMembers := prodBitEncoding B_blackLeafHostGroupMembers blackBigonStackSortedOutputBits

/-- Select the same ordered fringe members as the paid group
writer. The other coordinate is the replayed word handle. -/
def blackLeafHostGroupMembersProgram : Program (Bool × BlackBigonStackSortedOutput)
    (List (ℕ × ℕ)) Input_blackLeafHostGroupMembers Members := by
  let side := projectFirst B_blackLeafHostGroupMembers blackBigonStackSortedOutputBits
  let receipt := projectSecond B_blackLeafHostGroupMembers blackBigonStackSortedOutputBits
  let measured := (projectFirst blackBigonStackRetainedOutputBits fringeSortStateBits).comp receipt
  let grouped := (projectFirst blackBigonStackReplayOutputBits blackBigonStackRetainedArcBits).comp measured
  let aliases := prodBitEncoding Names_blackLeafHostGroupMembers (prodBitEncoding (listBitEncoding Pair_blackLeafHostGroupMembers) (listBitEncoding Pair_blackLeafHostGroupMembers))
  let placed := (projectFirst blackBigonProjectedReplayOutputBits aliases).comp grouped
  let sweep := listBitEncoding archivedHostLeafPathBits
  let stored := (projectFirst sortedFringeGroupedStateBits sweep).comp placed
  let directory := (projectSecond (prodBitEncoding addressedWordBits Pair_blackLeafHostGroupMembers) Names_blackLeafHostGroupMembers).comp stored
  let sorted := (projectSecond blackBigonStackRetainedOutputBits fringeSortStateBits).comp receipt
  let groups := (projectFirst (prodBitEncoding Names_blackLeafHostGroupMembers Names_blackLeafHostGroupMembers) (listBitEncoding Pair_blackLeafHostGroupMembers)).comp sorted
  let left := (projectFirst Names_blackLeafHostGroupMembers Names_blackLeafHostGroupMembers).comp groups
  let right := (projectSecond Names_blackLeafHostGroupMembers Names_blackLeafHostGroupMembers).comp groups
  let chosen := (selectByBool Names_blackLeafHostGroupMembers).comp (side.fanout (right.fanout left))
  let name := projectSecond Names_blackLeafHostGroupMembers N_blackLeafHostGroupMembers
  let address := (selectFramedListGetD N_blackLeafHostGroupMembers 0).comp (name.fanout (projectFirst Names_blackLeafHostGroupMembers N_blackLeafHostGroupMembers))
  exact (retainedWordRow (name.fanout address)).comp (directory.fanout chosen)

/-- At the literal clock the same printed retiring mark chooses
the factor's original shore. -/
def blackLeafHostGroupMembersAtStepProgram :
    Program (FieldedCheckerboardStep × BlackBigonStackSortedOutput) (List (ℕ × ℕ))
      (prodBitEncoding fieldedCheckerboardStepBits blackBigonStackSortedOutputBits) Members := by
  let step := projectFirst fieldedCheckerboardStepBits blackBigonStackSortedOutputBits
  let marks := blackBigonProjectedMarksProgram.comp step
  let encoded := prodBitEncoding boolBitEncoding N_blackLeafHostGroupMembers
  let chosen := (projectFirst encoded encoded).comp marks
  let side := (projectFirst B_blackLeafHostGroupMembers N_blackLeafHostGroupMembers).comp chosen
  exact blackLeafHostGroupMembersProgram.comp
    (side.fanout (projectSecond fieldedCheckerboardStepBits blackBigonStackSortedOutputBits))

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (letter : ℕ → NativeSourceOneSegment sources one)

local notation "Roster" => NativeFringeEntry.Roster sources one L V
local notation "tape" => NativeSourceOneSegment.tape L V letter

end SymPlGH.Record
