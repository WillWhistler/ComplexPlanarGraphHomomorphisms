module

public import SymPlGH.Problem.BlackLeaf.BlackLeafStackRuntime
public import SymPlGH.Problem.Native.NativeGroupedFringeClosure
public import SymPlGH.Problem.Native.NativeWirePairProgram
public import SymPlGH.Complexity.Structured.OptionMap

/-!
# The genuine bent state of the emitted retiring black leaf

The grouped decoder closes by its paid counit. Its filled state
uses the opposite orientation of that same entire signed word,
with one literal dual instruction in the edit history.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry

abbrev N_blackLeafRetiredState := natBitEncoding
abbrev W_blackLeafRetiredState := addressedWordBits
abbrev Pair_blackLeafRetiredState := prodBitEncoding N_blackLeafRetiredState N_blackLeafRetiredState
abbrev BlackLeafRetiredState.Tip := blackLeafNumberedTipBits
open BlackLeafRetiredState

/-- Keep the original tip numeral and write the whole old input
in its genuine bent orientation. -/
def blackLeafRetiredStateProgram : Program BlackLeafNumberedTip BlackLeafNumberedTip Tip Tip := by
  let name := projectFirst N_blackLeafRetiredState groupedWordStateBits
  let group := projectSecond N_blackLeafRetiredState groupedWordStateBits
  let paired := nativeWirePairProgram.comp group
  let words := (projectFirst W_blackLeafRetiredState Pair_blackLeafRetiredState).comp paired
  let mate := (projectSecond N_blackLeafRetiredState N_blackLeafRetiredState).comp ((projectSecond W_blackLeafRetiredState Pair_blackLeafRetiredState).comp paired)
  exact name.fanout (words.fanout mate)

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (letter : ℕ → NativeSourceOneSegment sources one)
  {side : Bool} {H : CheckerboardEncoderControl R side (if side then rc else lc) embed}

local notation "tape" => NativeSourceOneSegment.tape L V letter

end SymPlGH.Record
