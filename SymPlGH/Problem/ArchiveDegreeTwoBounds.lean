module

public import SymPlGH.Problem.Selected.SelectedHostFactors

/-!
# Size and persistence of the degree-two archive

The transition writes one framed row at the new owner. Earlier
typed occurrences retain both their bindings and their fetched
physical factor tapes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

variable {Name : Type} [BEq Name] [LawfulBEq Name] (encoding : BitEncoding Name)

private abbrev Row := prodBitEncoding natBitEncoding selectedHostRecipeBits

end SymPlGH.Record
