module

public import SymPlGH.Problem.HostFringeShoreRead

/-!
# Replay the original marked black host

A supplied original black socket opens its live host word.
The replay tape swaps adjacent fringes of opposite shores.
All other host words retain their order and visits.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner
open SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.Structured SymPlGH.TwoSorted

abbrev N_originalBlackHostReplay := natBitEncoding
abbrev OriginalBlackHostReplay.Slot := sumBitEncoding checkerboardSocketPairBits N_originalBlackHostReplay
open OriginalBlackHostReplay
abbrev Word_originalBlackHostReplay := listBitEncoding Slot
abbrev Words_originalBlackHostReplay := listBitEncoding Word_originalBlackHostReplay
abbrev OriginalBlackHostReplay.Tags := listBitEncoding boolBitEncoding
private abbrev Fringe := listBitEncoding (prodBitEncoding boolBitEncoding N_originalBlackHostReplay)

/-- The rows replayed from the original black host: its degree-two host slot rows and the marks. -/
abbrev BlackHostReplayRows := List (List DegreeTwoHostSlot) × List Bool
/-- The bit encoding of `BlackHostReplayRows`, as pairs of `Words` and `Tags`. -/
abbrev blackHostReplayRowsBits : BitEncoding BlackHostReplayRows := prodBitEncoding Words_originalBlackHostReplay Tags

private abbrev Input := prodBitEncoding Slot blackHostReplayRowsBits

end SymPlGH.Record
