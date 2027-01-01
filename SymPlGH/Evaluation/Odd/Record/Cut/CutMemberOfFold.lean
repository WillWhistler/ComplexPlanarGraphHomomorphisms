module

public import SymPlGH.Evaluation.Odd.Record.TabReadout
public import SymPlGH.Evaluation.Odd.Record.JoinTop
public import SymPlGH.Complexity.Structured.FramedListDropLast

/-!
# The tables of the cut members from the tables of a corner family

Lemma 15.24 (the cut members acting on the compressed word; brackets are changed in one space by
multiplying the cross Gram by the inverse target Gram; the coordinate
of a projected ambient vector is `G^{-1}B^*e_i`).

`MemberFoldTables` states what the computation of Lemma 15.24 supplies: one program printing, from the tree input, two
basis tuples and a list of labels, the tables of a corner family `g` of the corner projection of the colour class map at
the actions of the cut members followed by the identity, and the vector tables of `g` at the ambient vectors of the
labels. From it, the table readout gives `CutMemberTables` (`cutMemberTables_of_memberFold`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open SymPlGH.Evaluation.Odd.Phase (PhysTreeInput physTreeInputBits)
open RecordDatum JoinCore JoinProg
open scoped BigOperators

local notation "NL" => listBitEncoding natBitEncoding

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerificationData R laws} {P : PhaseRecipe R laws} {E : TreeEncoding P}

end SymPlGH.Evaluation.Odd.Record
