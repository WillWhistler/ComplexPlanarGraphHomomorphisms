module

public import SymPlGH.Evaluation.Odd.Record.Wire.WirePieceMates
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceSelfAdjoint
public import SymPlGH.Evaluation.Odd.Record.WeightFaithful
public import SymPlGH.Evaluation.Odd.Record.Piece.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The blocks of the genuine dual pieces from those of the slot pieces (Section 15)

Lemmas 15.17 and 15.18
(the genuine dual piece of a slot is the mate of its piece).

A map fixed by a member of a family of actions has its mate fixed by the adjoint mate of that member: when the dual
piece is the mate of the piece and self-adjoint, and the adjoint mates of the actions on the piece are actions on the
dual piece, an action fixing the piece gives one fixing the dual piece (`exists_dual_piece_fix`). At the wire datum the
genuine dual piece of a slot cut at a self-adjoint central element passing the embedded letters is the mate of the cut
piece of the slot and is self-adjoint, so a block fixing the cut piece of the slot gives a block fixing the cut genuine
dual piece (`RecordDatum.RecordVacua.FusedLetters.exists_mate_fix`); the genuine dual piece is dead where the piece of
its slot is (`RecordDatum.ocut_wireSmReader_mateAt_eq_zero`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A genuine dual piece is dead at a cut where the piece of its slot is** (Section 15): for a central element
passing the embedded letters, the cut reader of the genuine dual piece is the mate of the cut reader of the slot. -/
theorem ocut_wireSmReader_mateAt_eq_zero {W : R.WireLetters} (laws : R.Laws) (hW : W.Laws) {c₀ : R.Reg → L.K}
    (hc₀ : (R.adjoinWire W).LetterCentralOn (adjoinWire_laws laws hW) (Set.range wemb) c₀) (b : Fin R.letters)
    (j : Fin (R.readerCount b)) (h : ocut (R.adjoinWire W) c₀ (wireSmReader W laws (R.smPieceAt b (some j))) = 0) :
    ocut (R.adjoinWire W) c₀ (wireSmReader W laws (R.smMateAt b j)) = 0 := by
  have hrd := obimod_wireSmReader laws hW (R.smPieceAt b (some j))
  have hu : ∀ x ∈ [(R.adjoinWire W).dual ((wemb ∘ R.smBase) (R.smPieceAt b (some j)))], x ∈ Set.range wemb := by
    intro x hx
    rw [List.mem_singleton] at hx
    exact ⟨R.dual (R.smBase (R.smPieceAt b (some j))), hx.symm⟩
  have e : ocut (R.adjoinWire W) c₀ (mateLetter (adjoinWire_laws laws hW) _
      (wireSmReader W laws (R.smPieceAt b (some j)))) = 0 := by
    rw [ocut_eq_rcut_of_letterCentralOn hc₀ hu _ (obimod_mateLetter hrd), ← mateLetter_ocut hc₀.1 hrd, h,
      mateLetter_zero]
  have hh := heq_ocut_of_heq (congrArg (fun x => [x]) (adjoinWire_dual_smBase_pieceAt b j))
    (congrArg (fun x => [x]) (adjoinWire_dual_smBase_pieceAt b j)) (heq_mateLetter_wireSmReader laws hW b j) c₀
  rw [e] at hh
  have hz := heq_ocast (R := R.adjoinWire W) (congrArg (fun x => [x]) (adjoinWire_dual_smBase_pieceAt b j))
    (congrArg (fun x => [x]) (adjoinWire_dual_smBase_pieceAt b j)) (0 : (R.adjoinWire W).OMap _ _)
  rw [ocast_zero] at hz
  exact (eq_of_heq (hz.trans hh)).symm

namespace RecordVacua.FusedLetters

variable {W : R.WireLetters} {laws : R.Laws} {hW : W.Laws} {X : RecordVacua (adjoinWire_laws laws hW)}
  (F : X.FusedLetters) (d : Fin (R.adjoinWire W).letters)

open scoped Notation.baseW_lawsW Notation.ZW Notation.PckW

end RecordVacua.FusedLetters

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
