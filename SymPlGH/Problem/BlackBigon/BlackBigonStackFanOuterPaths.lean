module

public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanFold

/-!
# Write the live outer corner paths at their numbered mate rows

Retained corners use the same operand order as the paid word
writer. Old readers stay in the directory when a live path changes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

abbrev N_blackBigonStackFanOuterPaths := natBitEncoding
abbrev B_blackBigonStackFanOuterPaths := boolBitEncoding
abbrev BlackBigonStackFanOuterPaths.Names := listBitEncoding N_blackBigonStackFanOuterPaths
open BlackBigonStackFanOuterPaths
abbrev Pair_blackBigonStackFanOuterPaths := prodBitEncoding N_blackBigonStackFanOuterPaths N_blackBigonStackFanOuterPaths
abbrev Occurrences_blackBigonStackFanOuterPaths := listBitEncoding Pair_blackBigonStackFanOuterPaths
abbrev BlackBigonStackFanOuterPaths.Orders := listBitEncoding B_blackBigonStackFanOuterPaths
abbrev BlackBigonStackFanOuterPaths.Paths := decoderStripPathsBits
abbrev BlackBigonStackFanOuterPaths.Read := prodBitEncoding Paths Orders
abbrev BlackBigonStackFanOuterPaths.Write := prodBitEncoding Read Occurrences_blackBigonStackFanOuterPaths

def blackBigonOuterPathProgram : Program ((DecoderStripPaths × List Bool) × (ℕ × ℕ))
    (List ℕ) (prodBitEncoding Read Pair_blackBigonStackFanOuterPaths) Names := by
  let stored := projectFirst Read Pair_blackBigonStackFanOuterPaths
  let paths := (projectFirst Paths Orders).comp stored
  let order := (projectSecond Paths Orders).comp stored
  let new := projectSecond Read Pair_blackBigonStackFanOuterPaths
  let flag := (projectFirst N_blackBigonStackFanOuterPaths N_blackBigonStackFanOuterPaths).comp new
  let mate := (projectSecond N_blackBigonStackFanOuterPaths N_blackBigonStackFanOuterPaths).comp new
  let first := (selectFramedListGetD B_blackBigonStackFanOuterPaths false).comp (flag.fanout order)
  let old := (firstValueForKey N_blackBigonStackFanOuterPaths Names []).comp (flag.fanout paths)
  let one := (singletonFramedList N_blackBigonStackFanOuterPaths).comp mate
  let left := (appendFramedList N_blackBigonStackFanOuterPaths).comp (old.fanout one)
  let right := (consFramedList N_blackBigonStackFanOuterPaths).comp (mate.fanout old)
  exact (selectByBool Names).comp (first.fanout (left.fanout right))

/-- Update exactly the emitted live flag/address pairs. Both
possible orders use the single mate address in that physical row. -/
def blackBigonFanOuterPathsProgram : Program ((DecoderStripPaths × List Bool) × List (ℕ × ℕ)) DecoderStripPaths
    Write Paths := by
  let stored := projectFirst Read Occurrences_blackBigonStackFanOuterPaths
  let old := (projectFirst Paths Orders).comp stored
  let actual := projectSecond Read Occurrences_blackBigonStackFanOuterPaths
  let keys := (mapFramedList (projectFirst N_blackBigonStackFanOuterPaths N_blackBigonStackFanOuterPaths)).comp actual
  let entries := (retainedWordRow blackBigonOuterPathProgram).comp (stored.fanout actual)
  let names := (appendFramedList N_blackBigonStackFanOuterPaths).comp (keys.fanout ((projectFirst Names (listBitEncoding Names)).comp old))
  let words := (appendFramedList Names).comp (entries.fanout ((projectSecond Names (listBitEncoding Names)).comp old))
  exact names.fanout words

end SymPlGH.Record
