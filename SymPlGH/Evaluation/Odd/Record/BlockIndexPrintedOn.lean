module

public import SymPlGH.Evaluation.Odd.Record.BlockIndexRecipe

/-!
# The block indices printed on a domain of shaped inputs

Lemmas 15.17 and 15.24 and Theorem 15.20
(the datum with the wire letters adjoined is read on the images of the inputs of the datum).

On the shared data with a table of pieces, the block indices of a tree index function and a cap index function read on
the word of pieces of the table (`VerShared.inputIdxAt`, `VerShared.inputCapIdxAt`); printed on a domain of shaped
inputs (`VerShared.IdxPrintedOn`), they give the product pair printed on it (`VerShared.exists_pairProgramIdxAtOn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum Bend

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace VerShared

variable (S : VerShared R laws) (pa : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin S.pieces)

/-- **The block indices of the vertices of a shaped input on a table of pieces**: the index function read on the word
of pieces of the table, the tree state and its labels. -/
abbrev inputIdxAt (J : S.TreeIndexFn) : S.InputIdxFn := fun x => J (S.pieceWordAt pa x) x.tree x.treeLabels

/-- **The block indices of the caps of a shaped input on a table of pieces**: the cap index function read on the word
of pieces of the table, the cap system and its labels. -/
abbrev inputCapIdxAt (J : S.CapIndexFn) : S.InputIdxFn := fun x => J (S.pieceWordAt pa x) x.caps x.capLabels

end VerShared

end SymPlGH.Evaluation.Odd.Record
