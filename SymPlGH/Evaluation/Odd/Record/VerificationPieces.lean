module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMonoidal
public import SymPlGH.Evaluation.Odd.Record.PassageWord

/-!
# The projection onto the selected pieces is the cut of the readers

See Section 15.

The projection onto the pieces of a word is the tensor product of the readers of its pieces, cut by the
component at the left end of the word (`pieceProj`). On a single piece it is the cut reader
(`VerificationData.pieceProj_reader`); on a joined word it is the projection of the first part tensored
with the uncut readers of the second (`VerificationData.pieceProj_append`): the cut stands at the left end,
and across the first part it is carried to the transported support by the readers themselves. The reader of a piece
is left-linear (`VerShared.reader_left`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordDatum

variable {p : ℕ} {base : Fin p → Fin R.letters}

/-- The reader word of every word of pieces is left linear. -/
theorem leftLinear_readerWord (rd : R.PieceReaders base) :
    ∀ U : List (Fin p), R.LeftLinear (readerWord laws rd U)
  | [] => leftLinear_oid laws []
  | _ :: _ => leftLinear_otensor laws _ _

/-- The cut respects heterogeneous equality along equalities of words. -/
theorem heq_ocut_of {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') {f : R.OMap u v}
    {g : R.OMap u' v'} (h : HEq f g) (z : R.Reg → L.K) : HEq (ocut R z f) (ocut R z g) := by
  subst hu hv
  cases eq_of_heq h
  rfl

/-- **The readers of a joined word** are the tensor product of the readers of the parts. -/
theorem readerWord_append (rd : R.PieceReaders base) :
    ∀ U V : List (Fin p), HEq (readerWord laws rd (U ++ V))
      (otensor laws (readerWord laws rd U) (readerWord laws rd V))
  | [], V => by
    show HEq (readerWord laws rd V) (otensor laws (oid laws []) (readerWord laws rd V))
    rw [oid_nil_otensor laws _ (leftLinear_readerWord rd V)]
  | a :: U, V => by
    show HEq (otensor laws (rd a) (readerWord laws rd (U ++ V)))
      (otensor laws (otensor laws (rd a) (readerWord laws rd U)) (readerWord laws rd V))
    rw [otensor_assoc laws]
    refine HEq.trans ?_ (heq_ocast _ _ _).symm
    exact heq_otensor rfl rfl (by simp) (by simp) HEq.rfl (readerWord_append rd U V)

end RecordDatum

namespace VerShared

/-- **The reader of a piece is left-linear**: it is the reader of its letter at its slot. -/
theorem reader_left (S : VerShared R laws) (a : Fin S.pieces) : R.LeftLinear (S.reader a) := by
  rw [S.reader_slotOf a]
  unfold RecordDatum.readerOfSlot
  split_ifs
  · exact R.leftLinear_leftExtend laws _
  · exact leftLinear_oid laws _

end VerShared

namespace VerificationData

variable (V : VerificationData R laws)

/-- **The projection onto a joined word**: the projection onto the first part tensored with the readers of
the second, the cut standing at the left end (Lemma 15.17). -/
theorem pieceProj_append (U W : List (Fin V.pieces)) :
    HEq (pieceProj laws V.reader V.comp (U ++ W))
      (otensor laws (pieceProj laws V.reader V.comp U) (readerWord laws V.reader W)) := by
  show HEq (ocut R V.comp (readerWord laws V.reader (U ++ W)))
    (otensor laws (ocut R V.comp (readerWord laws V.reader U)) (readerWord laws V.reader W))
  rw [otensor_ocut_left laws V.comp_central]
  exact RecordDatum.heq_ocut_of (List.map_append ..) (List.map_append ..) (readerWord_append (laws := laws) V.reader U W) _

end VerificationData

end SymPlGH.Evaluation.Odd.Record
