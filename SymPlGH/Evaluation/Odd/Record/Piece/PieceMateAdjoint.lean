module

public import SymPlGH.Evaluation.Odd.Record.Wire.WirePieceMates
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceSelfAdjoint
public import SymPlGH.Evaluation.Odd.Record.EntryBentReaders
public import SymPlGH.Evaluation.Odd.Structure.MateAdjointMirror
public import SymPlGH.Evaluation.Odd.Record.Piece.Notation

/-!
# The adjoint of the mate of a cut slot piece is its cut genuine dual piece (Section 15)

Lemma 15.18 (the genuine dual piece of a slot is the mate of its piece), Lemma 15.17.

For fused letters reading the letters of the pieces on words, a side `s` on whose pair word both the piece of a reader
slot and its genuine dual piece are read (`pieceCutAt`: the cut reader carried to that word), and a pairing of the
pair word with itself by the cup of the letter of the piece carried by the two readings, the adjoint of the mate of the
cut piece of the slot is the cut genuine dual piece (`mateAdjoint_pieceCutAt_mate`, from the general
`mateAdjoint_pieceCutAt` for a piece and its mate): the mate is `φ'† Θ^∨ φ'`
(`wordRd_mate_conj`), the mate of the cut reader is the cut mate reader, and that piece is self-adjoint.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {W : R.WireLetters}

namespace RecordVacua.FusedLetters

variable {laws : R.Laws} {hW : W.Laws} {X : RecordVacua (adjoinWire_laws laws hW)} (F : X.FusedLetters)
  (d : Fin (R.adjoinWire W).letters)

open scoped Notation.baseW_lawsW Notation.Zs

/-- **The cut reader of a piece read on the pair word of a side**, for a proof that the letter of the piece is read
on that word. -/
def pieceCutAt (c₀ : R.Reg → L.K) (s : Bool) (a : Fin R.slotMatePieces)
    (h : F.fl (baseW a) = [fusedX (R.adjoinWire W) d s, fusedY (R.adjoinWire W) d s]) : Zs s ⟶ Zs s :=
  wordRd lawsW (oadj lawsW (ocast (R.adjoinWire W) rfl h (F.φ (baseW a)))) ≫
    wordRd lawsW (ocut (R.adjoinWire W) c₀ (wireSmReader W laws a)) ≫
      wordRd lawsW (ocast (R.adjoinWire W) rfl h (F.φ (baseW a)))

/-- The transported chart of a slot piece is an isometry. -/
theorem ocast_φ_iso (a : Fin R.slotMatePieces) {Z : List (Fin (R.adjoinWire W).letters)} (h : F.fl (baseW a) = Z) :
    ocomp lawsW (oadj lawsW (ocast (R.adjoinWire W) rfl h (F.φ (baseW a))))
      (ocast (R.adjoinWire W) rfl h (F.φ (baseW a))) = oid lawsW [baseW a] := by
  rw [ocomp_oadj_ocast]
  exact F.φ_iso (baseW a)

end RecordVacua.FusedLetters

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
