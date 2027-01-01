module

public import SymPlGH.Problem.White.WhiteBigonHostRecipe
public import SymPlGH.Problem.White.WhiteBigonHostIntervalProgram

/-!
# Store the original mixed slots of a joined white host

The two retained corners are supplied at the heads of the measured
positive contours. The other slots can include decoder fringes and
earlier paid passages. Convert their cyclic order to the host direction
before placing the unary strip at the two measured cuts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

variable {Slot Strip : Type} (slotBits : BitEncoding Slot) (stripBits : BitEncoding Strip)

private abbrev N := natBitEncoding
private abbrev Gaps := prodBitEncoding N N
local notation "Ends" => prodBitEncoding slotBits slotBits
local notation "Word" => listBitEncoding slotBits
local notation "Tails" => prodBitEncoding Word Word
local notation "Paid" => prodBitEncoding Gaps stripBits

attribute [local irreducible] whiteBigonHostRecipeProgram whiteBigonHostIntervalsProgram

end SymPlGH.Record
