module

public import SymPlGH.Evaluation.Odd.Record.HeightColumns

/-!
# The cap of the fold of a comb with values of fixed size

See Section 15.

The cap of the fold with the extension `combX` (`combX_capC`) asks every value of the tree to be the value of a node
of one verification datum, with its bounds (`NodeBounds`). In the comb of a word the right letters are read at the members
reached along the word, so their values belong to other members; they are finitely many and of bounded size. The cap
`combX_capL` allows values of size at most a constant `c₁` beside the values of nodes: every value of a node with a
record of polynomial size has polynomial size (`nodeBounds_size_le`, the cap at a one-leaf tree), the records are bounded
along the tree from the sizes of the tables (`recOK_evals`), and the tables of the values of fixed size are of fixed
size.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement
open RecordDatum VerificationData JoinCore JoinProg
open VerShared (classAverageOp opCoords)
open scoped BigOperators

namespace Height

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The tables of a value are part of its encoding. -/
theorem tabSize_le_valSize (X : FoldExt (recPres L)) (x : NodeVal L.K × X.E) :
    (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding
      (recPres L).bitEncoding))))).size x.1.1 ≤ (valXBits (recPres L) X).size x := by
  simp only [valXBits, nodeValBits, prodBitEncoding_size]
  omega

end Height

end SymPlGH.Evaluation.Odd.Record
