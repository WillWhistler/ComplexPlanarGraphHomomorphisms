module

public import SymPlGH.Evaluation.Odd.Record.MatePieceBlocks
public import SymPlGH.Evaluation.Odd.Record.DualPiecePositions
public import SymPlGH.Evaluation.Odd.Record.Piece.Notation

/-!
# The position laws of the genuine dual pieces from those of the slot pieces (Section 15)

Lemma 15.17 (each selected piece has its own pair `(i, j)`), Lemma 15.18 (the genuine dual piece of a slot is
the mate of its piece).

A piece obeys the position law at a vacuum when one block fixes it through the left fused action and the others kill
it, and likewise on the right (`RecordDatum.RecordVacua.FusedLetters.PosLawAt`). When the adjoint mate of the right
(left) fused action of every block on the piece of a slot is the left (right) fused action of the same block on its
genuine dual piece, the genuine dual piece obeys the position law wherever the piece of its slot does, the two sides
exchanged (`RecordDatum.RecordVacua.FusedLetters.posLawAt_mateAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

namespace RecordVacua.FusedLetters

variable {W : R.WireLetters} {laws : R.Laws} {hW : W.Laws} {X : RecordVacua (adjoinWire_laws laws hW)}
  (F : X.FusedLetters) (d : Fin (R.adjoinWire W).letters)
  (hdd : (R.adjoinWire W).dual ((R.adjoinWire W).dual d) = d) (ξ : L.K)

open scoped Notation.baseW_lawsW Notation.ZW Notation.PckW

set_option hygiene false in
local notation "TL" v:max k:max hH:max b:max => ((λ_ _).inv ≫ ((X.rU v ≫ X.rQ v k) ▷ _) ≫
  wordRd lawsW (X.fusedLact d hdd ξ v k hH b))

set_option hygiene false in
local notation "TR" v:max k:max hH:max b:max => ((ρ_ _).inv ≫ (_ ◁ (X.rU v ≫ X.rQ v k)) ≫
  wordRd lawsW (X.fusedRact d hdd ξ v k hH b))

set_option hygiene false in
local notation "HWd" => [d, (R.adjoinWire W).dual d, d, (R.adjoinWire W).dual d, d, (R.adjoinWire W).dual d, d,
  (R.adjoinWire W).dual d]

end RecordVacua.FusedLetters

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
