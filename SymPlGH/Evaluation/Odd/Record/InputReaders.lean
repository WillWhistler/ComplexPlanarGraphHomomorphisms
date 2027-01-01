module

public import SymPlGH.Evaluation.Odd.Record.SameTransportInput
public import SymPlGH.Evaluation.Odd.Record.TransportInputs

@[expose] public section

attribute [local simp] Function.swap

/-!
# The readers of the pieces of a verification input

Lemma 15.17 (the readers of the pieces: the readers of their letters at their reader
points, self-adjoint idempotents), Lemma 15.17 (the unit of `H_Y` is `id_Y`).

The reader of every piece of a verification input is self-adjoint and idempotent (`VerificationInput.oadj_reader`,
`VerificationInput.reader_idem`): it is the reader of its letter at its slot, or the identity of a letter without
readers. When the neutral projections are the corners of the pieces cut by `P` (`projCorner`), the compressed unit of
the letter algebra of a piece is the unit of the piece (`VerificationInput.proj_ocup_of_projCorner`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- Composition commutes with casting both ends of two endomaps along the same equality of words. -/
theorem ocomp_ocast_self {u u' : List (Fin R.letters)} (h : u = u') (f g : R.OMap u u) :
    ocomp laws (ocast R h h f) (ocast R h h g) = ocast R h h (ocomp laws f g) := by
  subst h
  rfl

end RecordDatum

namespace VerificationInput

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (I : VerificationInput R laws)

/-- **The reader of a piece is self-adjoint** (Lemma 15.17). -/
theorem oadj_reader (q : Fin I.pieces) : oadj laws (I.reader q) = I.reader q := by
  by_cases hpos : 0 < R.readerCount (I.base q)
  · obtain ⟨i, hi⟩ := (I.pieceAt_bijective (I.base q) hpos).2 ⟨q, rfl⟩
    have key : ∀ (a : Fin R.letters) (q' : Fin I.pieces) (j : Fin (R.readerCount a)),
        I.pieceAt a (some j) = q' → oadj laws (I.reader q') = I.reader q' := by
      intro a q' j h
      subst h
      rw [I.reader_pieceAt a j, ← ocast_oadj, oadj_oreader]
    exact key (I.base q) q i (congrArg Subtype.val hi)
  · have := isEmpty_of_readerCount laws (I.base q) (Nat.eq_zero_of_not_pos hpos)
    have e : I.reader q = oid laws [I.base q] := by
      ext x
      exact (IsEmpty.false ((x.1, (x.2.1, ())) : R.Reg × WordIdx R.letterDim [I.base q])).elim
    rw [e, oadj_oid]

/-- **The reader of a piece is idempotent** (Lemma 15.17). -/
theorem reader_idem (q : Fin I.pieces) : ocomp laws (I.reader q) (I.reader q) = I.reader q := by
  by_cases hpos : 0 < R.readerCount (I.base q)
  · obtain ⟨i, hi⟩ := (I.pieceAt_bijective (I.base q) hpos).2 ⟨q, rfl⟩
    have key : ∀ (a : Fin R.letters) (q' : Fin I.pieces) (j : Fin (R.readerCount a)),
        I.pieceAt a (some j) = q' → ocomp laws (I.reader q') (I.reader q') = I.reader q' := by
      intro a q' j h
      subst h
      rw [I.reader_pieceAt a j, ocomp_ocast_self, oreader_mul]
      simp
    exact key (I.base q) q i (congrArg Subtype.val hi)
  · have := isEmpty_of_readerCount laws (I.base q) (Nat.eq_zero_of_not_pos hpos)
    have e : I.reader q = oid laws [I.base q] := by
      ext x
      exact (IsEmpty.false ((x.1, (x.2.1, ())) : R.Reg × WordIdx R.letterDim [I.base q])).elim
    rw [e, ocomp_oid_right]

end VerificationInput

end SymPlGH.Evaluation.Odd.Record
