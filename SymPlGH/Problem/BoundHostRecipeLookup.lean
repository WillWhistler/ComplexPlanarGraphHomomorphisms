module

public import SymPlGH.Problem.BoundHostDirectory

/-!
# Fetch a host product at its paid owner address

Each archived row records the handle of its whole old input and
its encoded recipe. The host binding selects the row whose input
handle agrees with the printed one.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

private abbrev N := natBitEncoding
private abbrev B := boolBitEncoding
private abbrev Key := prodBitEncoding N N
private abbrev Occurrence := boundHostOccurrenceBits
private abbrev Host := prodBitEncoding hostOccurrenceStorageBits boundHostSlotBits

variable {Recipe : Type} (recipeBits : BitEncoding Recipe) (fallback : Recipe)

private abbrev Row := prodBitEncoding N recipeBits
private abbrev Archive := listBitEncoding (Row recipeBits)

end SymPlGH.Record
