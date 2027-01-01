module

public import SymPlGH.Evaluation.Odd.Record.InsertDensity
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceProjReaders
public import SymPlGH.Evaluation.Odd.Record.PassageRange
public import SymPlGH.Evaluation.Odd.Record.PassageWord

/-!
# The projection onto the selected word passes an inserted state

Lemma 15.17 (the projection onto a piece is its reader, a self-adjoint
bimodule projection), Lemma 13.27 (a reader before an inserted state with label
`g` moves from slot `i` to slot `g(i)`; a reader after it is not moved), Theorem 15.20.

For a state `X` twisted by `α_g`, right-linear, and a component fixed by `α_g`, the projection onto
the word of pieces `g(Wl) Um Wr` after the insertion `1_l ⊗ X ⊗ 1_r` absorbs the projection onto
`Wl Wr` before it, on both sides (`insertOp_pass_left`, `insertOp_pass_right`): these are the two
conditions of `stateDensity_insertOp`.

* `selL_mul_self`: the product of readers at distinct positions is idempotent.
* `oadj_pieceProj`: the projection onto a word of pieces is self-adjoint.
* `atUnit_insertTensor`: the value at the unit of `1_l ⊗ X ⊗ 1_r` is `growOp l r X`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

end RecordDatum

namespace VerificationData
open VerShared (pieceSlots)

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

end VerificationData

namespace VerShared

open RecordDatum
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-- The reader of a piece is self-adjoint. -/
theorem oadj_reader (p : Fin V.pieces) : oadj laws (V.reader p) = V.reader p := by
  rw [V.reader_slotOf p]
  exact oadj_readerOfSlot laws _

/-- The readers of a word of pieces are self-adjoint. -/
theorem oadj_readerWord : ∀ U : List (Fin V.pieces),
    oadj laws (readerWord laws V.reader U) = readerWord laws V.reader U
  | [] => oadj_oid (laws := laws) []
  | p :: U => by
    show oadj laws (otensor laws (V.reader p) (readerWord laws V.reader U)) = _
    rw [oadj_otensor laws _ _ (V.obimod_reader p).2.2 (V.obimod_readerWord U).2.1, V.oadj_reader p,
      oadj_readerWord U]
    rfl

/-- The projection onto a word of pieces at a self-adjoint central `z` is self-adjoint. -/
theorem oadj_pieceProj_at {z : R.Reg → L.K} (hz : R.IsCentral z) (hzs : R.star z = z) (U : List (Fin V.pieces)) :
    oadj laws (pieceProj laws V.reader z U) = pieceProj laws V.reader z U := by
  show oadj laws (ocut R z (readerWord laws V.reader U)) = ocut R z (readerWord laws V.reader U)
  rw [oadj_ocut laws hz _ (V.obimod_readerWord U).2.1, V.oadj_readerWord U, hzs]

end VerShared

namespace VerificationData

open RecordDatum
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- **The projection onto a word of pieces is self-adjoint** (Lemma 15.17: the readers are
self-adjoint projections, the component a self-adjoint central idempotent). -/
theorem oadj_pieceProj (U : List (Fin V.pieces)) :
    oadj laws (pieceProj laws V.reader V.comp U) = pieceProj laws V.reader V.comp U :=
  V.oadj_pieceProj_at V.comp_central V.star_comp U

/-- The projection onto a word of pieces is left linear. -/
theorem leftLinear_pieceProj (U : List (Fin V.pieces)) :
    R.LeftLinear (pieceProj laws V.reader V.comp U) := (V.obimod_pieceProj U).1

end VerificationData

end SymPlGH.Evaluation.Odd.Record
