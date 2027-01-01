module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberReaderTerms
public import SymPlGH.Evaluation.Odd.Record.Member.MemberRootTwist

/-!
# The cut of the empty word by a realized left multiplication

Lemma 13.19 (the left multiplications by actual elements), Lemma 15.17.

At a line placement, when the left multiplication by a central element `z` of the reference is realized, the cut of the
identity of the empty word by `z` is realized as an opened map (`LinePlacement.ORealized.ocut_oid`): its value at the
unit is the left multiplication beside the empty word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Fine SymPlGH.CopyPartition
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {T : Type} [Fintype T] [DecidableEq T] {qP : ℕ} {Pr : Presentation qP qP}
  {Rp : ResiduePalette Pr} (Lp : LinePlacement D sortP T (Rp := Rp)) (ι : Matrix T D.Reg ℂ) (laws : D.Laws)

/-- **The cut of the empty word by an element with realized left multiplication is realized.** -/
theorem ORealized.ocut_oid {z : D.Reg → L.K} (hL : Lp.Realized ι .ref .ref ((D.leftMul z).map L.complexEmbedding)) :
    Lp.ORealized ι laws (RecordDatum.ocut D z (RecordDatum.oid laws [])) := by
  unfold ORealized
  refine (hL.kron Lp ι (Realized.one Lp ι (.word []))).congr Lp ι ?_
  rw [RecordDatum.atUnit_ocut, RecordDatum.atUnit_oid, Matrix.mul_one, kronOne_map]

end LinePlacement

end SymPlGH.Evaluation.Odd.Record
