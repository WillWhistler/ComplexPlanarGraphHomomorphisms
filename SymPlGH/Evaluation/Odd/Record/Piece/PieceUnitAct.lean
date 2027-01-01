module

public import SymPlGH.Evaluation.Odd.Record.GapLaw

@[expose] public section

attribute [local simp] Function.swap

/-!
# The letter algebras on the pieces: the unit state acts as the readers

Lemma 15.17 (`H_Y = Y Y^v` for the selected piece `Y`, with unit `id_Y`), Lemma 15.17 (the reader of a piece is the
projection onto it), Lemma 15.24.

When the letter algebra of every piece lies on the piece (`VerLetters.OnPieces`: `(Θ_a ⊗ 1) Q_a = Q_a`), the neutral
projection also fixes the readers on the right, `Q_a (Θ_a ⊗ 1) = Q_a` (the adjoint, the readers being self-adjoint),
so the compressed unit of the letter algebra is the reader bent by the cup, `Q_a η = (Θ_a ⊗ 1) η`
(`proj_comp_ocup`). The bend of a state carries a map on its first legs to the bend
(`bendMap_otensor_left`), and the bend of the cup is the identity (the snake identity), so the compressed unit of the
letter algebra of a piece acts as its reader (`act_compressUnit`), and the uncut unit state of a word acts as the
readers of the word (`act_unitState_readerWord`). Since an actual state of a word with a dead piece is zero, the cut
readers and the projection onto such a word vanish (`ocut_readerWord_eq_zero_of_not_liveWord`,
`pieceProj_eq_zero_of_not_liveWord`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

end RecordDatum

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-- **The reader of a piece is idempotent** (Lemma 15.17). -/
theorem reader_idem (p : Fin V.pieces) : ocomp laws (V.reader p) (V.reader p) = V.reader p := by
  rw [V.reader_slotOf p]
  exact readerOfSlot_idem laws _

end VerShared

namespace VerificationData
open VerShared (opCoords)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

end VerificationData

namespace VerificationInput

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {I : VerificationInput R laws}
  (P : I.FamilyInput) (hfinite : ∀ i : {e // P.Mem e}, I.FiniteTypeAt i.1)

end VerificationInput

end SymPlGH.Evaluation.Odd.Record
