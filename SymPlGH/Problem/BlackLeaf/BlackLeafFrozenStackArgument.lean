module

public import SymPlGH.Problem.BlackLeaf.BlackLeafFrozenStack

/-!
# Read the freshly saved host tape used to issue the detached norm
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source.MapCode SymPlGH.Complexity.Structured
open SymPlGH.NativeOwner SymPlGH.TwoSorted.NativeFringeEntry

abbrev Input_blackLeafFrozenStackArgument := blackLeafFrozenStackInputBits
abbrev BlackLeafFrozenStackArgument.Request := blackLeafResolvedFreezeInputBits liveCornerLiteralRootInputBits
open BlackLeafFrozenStackArgument
abbrev BlackLeafFrozenStackArgument.Words := prodBitEncoding groupedWordStateBits (listBitEncoding natBitEncoding)

/-- Issue a norm request on the original archived host row, using
the very argument of the chronological stacked replay. -/
def blackLeafFrozenStackArgumentProgram :
    Program BlackLeafFrozenStackInput BlackLeafStackRuntimeInput Input_blackLeafFrozenStackArgument blackLeafStackRuntimeInputBits := by
  let freeze := blackLeafLiveCornerFreezeProgram.comp (projectFirst Request Words)
  exact blackLeafFrozenStackArgument.comp (freeze.fanout (Program.identity Input_blackLeafFrozenStackArgument))

end SymPlGH.Record
