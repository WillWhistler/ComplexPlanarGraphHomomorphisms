module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotTwist
public import SymPlGH.Evaluation.Odd.Record.ProjCorners
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceCornerMate
public import SymPlGH.Evaluation.Odd.Record.LetterFrobeniusPhys

/-!
# The slot twists of the readers and of the corners

Lemma 13.27 (`α_g` moves the reader slots: `(α_g ⊗ 1) Θ_i = Θ_{g(i)} (α_g ⊗ 1)`), Lemma 15.17
(the letter algebra of a piece is the corner of its reader), Lemma 15.17.

The completions of plain maps (identities, cups, the product of a letter algebra) are fixed by the slot twists, and the
twists commute with composites and tensor products; so the twist of the corner of a reader is the corner of the twisted
reader (`otwist_letterCorner`, `otwist_letterBend`). The readers of pieces over the reader slots of their letters are
slot covariant (`RecordDatum.reader_pieceTw_heq_of`, from `Laws.reader_slotAction`; at a verification input
`VerificationInput.reader_pieceTw_heq`), hence so are the corners of the pieces, and the
neutral projections `P C` of a verification input are slot covariant as soon as `P` is
(`VerificationInput.projSlotCovariant_projCorner`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- Every completion is left linear. -/
theorem leftLinear_ocomplete {u v : List (Fin R.letters)}
    (f : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K) : R.LeftLinear (ocomplete laws f) := by
  unfold ocomplete
  rw [completion_eq_leftExtend]
  exact R.leftLinear_leftExtend laws _

/-- Composing a left linear map after any map gives a left linear map. -/
theorem leftLinear_ocomp_of_left {u v w : List (Fin R.letters)} {h : R.OMap v w} (hh : R.LeftLinear h)
    (f : R.OMap u v) : R.LeftLinear (ocomp laws h f) := by
  rw [R.eq_leftExtend_atUnit laws hh, ocomp, compNode_leftExtend]
  exact R.leftLinear_leftExtend laws _

/-- The twist fixes identities. -/
theorem otwist_oid (g : R.Perms) (u : List (Fin R.letters)) : otwist laws g (oid laws u) = oid laws u := by
  rw [oid_eq_ocomplete, otwist_ocomplete]

/-- The twist fixes cups. -/
theorem otwist_ocup (g : R.Perms) (b : Fin R.letters) : otwist laws g (ocup laws b) = ocup laws b :=
  otwist_ocomplete laws g _

/-- The twist fixes the physical product. -/
theorem otwist_physMul (g : R.Perms) (b : Fin R.letters) : otwist laws g (physMul laws b) = physMul laws b :=
  otwist_ocomplete laws g _

/-- The twist commutes with the physical left multiplication. -/
theorem otwist_physLMul (g : R.Perms) (b : Fin R.letters) (y : R.OMap [] [b, R.dual b]) :
    otwist laws g (physLMul laws b y) = physLMul laws b (otwist laws g y) := by
  unfold physLMul
  rw [otwist_ocomp laws g (leftLinear_ocomplete laws _), otwist_physMul, otwist_otensor, otwist_oid]

/-- The twist commutes with the physical right multiplication. -/
theorem otwist_physRMul (g : R.Perms) (b : Fin R.letters) (y : R.OMap [] [b, R.dual b]) :
    otwist laws g (physRMul laws b y) = physRMul laws b (otwist laws g y) := by
  unfold physRMul
  rw [otwist_ocomp laws g (leftLinear_ocomplete laws _), otwist_physMul, otwist_otensor, otwist_oid]

/-- **The twist of a corner** is the corner of the twist. -/
theorem otwist_letterCorner (g : R.Perms) (b : Fin R.letters) (θ : R.OMap [] [b, R.dual b]) :
    otwist laws g (letterCorner laws b θ) = letterCorner laws b (otwist laws g θ) := by
  unfold letterCorner
  rw [otwist_ocomp laws g (show R.LeftLinear (physLMul laws b θ) from
      leftLinear_ocomp_of_left laws (leftLinear_ocomplete laws _) _), otwist_physLMul, otwist_physRMul]

/-- **The slot twist of a reader of a letter** moves its slot (Lemma 13.27: `(α_g ⊗ 1) Θ_i = Θ_{g(i)} (α_g ⊗ 1)`). -/
theorem otwist_oreader (g : R.Perms) (b : Fin R.letters) (i : Fin (R.readerCount b)) :
    otwist laws g (oreader laws b i) = oreader laws b (R.readerAct g b i) := by
  unfold otwist oreader
  rw [atUnit_leftExtend]
  congr 1
  unfold wordReader
  rw [slotTwist_submatrix]
  congr 1
  unfold slotTwist
  rw [laws.reader_slotAction b i g, Matrix.mul_assoc, kron_one_mul_kron_one, R.slotAction_mul_inv laws,
    Matrix.one_kronecker_one, Matrix.mul_one]

/-- **The readers of pieces over the reader slots of their letters are slot covariant** (Lemma 13.27: an ordinary
actual reader is moved by the slot permutation). The pieces lie over letters, the piece at each reader slot of a letter
with readers carries the reader of that slot, and these pieces are all the pieces over the letter. A slot move takes
the piece of slot `i` to the piece of slot `g_s(i)` and keeps the other pieces. Then the reader of the moved piece is
the slot twist of the reader of the piece, `(α_g ⊗ 1) Θ_i (α_g⁻¹ ⊗ 1) = Θ_(g_s(i))`; a letter without readers has no
coordinates. -/
theorem reader_pieceTw_heq_of {p : ℕ} {base : Fin p → Fin R.letters}
    {pieceAt : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin p}
    (base_pieceAt : ∀ a i, base (pieceAt a i) = a)
    (pieceAt_bijective : ∀ a : Fin R.letters, 0 < R.readerCount a → Function.Bijective fun i : Fin (R.readerCount a) =>
      (⟨pieceAt a (some i), base_pieceAt a (some i)⟩ : {q : Fin p // base q = a}))
    (reader : R.PieceReaders base)
    (reader_pieceAt : ∀ (a : Fin R.letters) (i : Fin (R.readerCount a)),
      reader (pieceAt a (some i)) = ocast R (congrArg (fun x => [x]) (base_pieceAt a (some i))).symm
        (congrArg (fun x => [x]) (base_pieceAt a (some i))).symm (oreader laws a i))
    (pieceTw : R.Perms → Fin p → Fin p)
    (pieceTw_pieceAt : ∀ g a i, pieceTw g (pieceAt a (some i)) = pieceAt a (some (R.readerAct g a i)))
    (pieceTw_other : ∀ g q, (¬ ∃ i, pieceAt (base q) (some i) = q) → pieceTw g q = q)
    (g : R.Perms) (q : Fin p) : HEq (reader (pieceTw g q)) (otwist laws g (reader q)) := by
  by_cases hpos : 0 < R.readerCount (base q)
  · obtain ⟨i, hi⟩ := (pieceAt_bijective (base q) hpos).2 ⟨q, rfl⟩
    have key : ∀ (b : Fin R.letters) (q' : Fin p) (j : Fin (R.readerCount b)),
        pieceAt b (some j) = q' → HEq (reader (pieceTw g q')) (otwist laws g (reader q')) := by
      intro b q' j h
      subst h
      rw [pieceTw_pieceAt, reader_pieceAt, reader_pieceAt, otwist_ocast, otwist_oreader]
      exact (heq_ocast _ _ _).trans (heq_ocast _ _ _).symm
    exact key (base q) q i (congrArg Subtype.val hi)
  · have hq : ¬ ∃ i, pieceAt (base q) (some i) = q := by
      rintro ⟨i, -⟩
      exact hpos (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
    have := isEmpty_of_readerCount laws (base q) (Nat.eq_zero_of_not_pos hpos)
    have e : reader q = oid laws [base q] := by
      ext x
      exact (IsEmpty.false ((x.1, (x.2.1, ())) : R.Reg × WordIdx R.letterDim [base q])).elim
    rw [pieceTw_other g q hq, e, otwist_oid]

end RecordDatum

namespace VerificationInput

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (I : VerificationInput R laws)

/-- **The readers of the pieces are slot covariant** (Lemma 13.27): the reader of the piece moved by `g` is the twist
of the reader of the piece. -/
theorem reader_pieceTw_heq (g : R.Perms) (p : Fin I.pieces) :
    HEq (I.reader (I.pieceTw g p)) (otwist laws g (I.reader p)) :=
  RecordDatum.reader_pieceTw_heq_of laws I.base_pieceAt I.pieceAt_bijective I.reader I.reader_pieceAt I.pieceTw
    I.pieceTw_pieceAt (fun g q hq => by unfold pieceTw; rw [dite_eq_right hq]) g p

end VerificationInput

end SymPlGH.Evaluation.Odd.Record
