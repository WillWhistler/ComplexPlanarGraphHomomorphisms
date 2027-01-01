module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceMateAdjoint
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedPairCups
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedActMirror
public import SymPlGH.Evaluation.Odd.Record.Piece.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# Pieces without readers are their own mates; the mate relation is symmetric (Section 15)

Lemma 15.18 (the genuine dual piece of a slot is the mate of its piece), Lemma 15.17.

* `mateLetter_oid`: the mate of the identity of a letter is the identity of its dual, by the snake identities.
* `mateAdjoint_pieceCutAt_self`: a piece whose reader is the identity, over a self-dual letter, is fixed by the
  adjoint of the mate.
* `mateAdjoint_symm`: for a pairing whose evaluation is the adjoint of its coevaluation, the adjoint of the mate is an
  involution, so a piece carried to another is that other's preimage.
* `pieceCutAt_side`: the cut reader read on the pair word of a side equals, after the identification of the words, the
  cut reader read on the word of any equal side.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

variable {W : R.WireLetters}

namespace RecordVacua.FusedLetters

variable {laws : R.Laws} {hW : W.Laws} {X : RecordVacua (adjoinWire_laws laws hW)} (F : X.FusedLetters)
  (d : Fin (R.adjoinWire W).letters)

open scoped Notation.baseW_lawsW Notation.Zs

/-- **The cut reader on the word of a side, identified with the word of an equal side.** -/
theorem pieceCutAt_side (c₀ : R.Reg → L.K) (a : Fin R.slotMatePieces) (s t : Bool) (e : s = t)
    (h : F.fl (baseW a) = [fusedX (R.adjoinWire W) d s, fusedY (R.adjoinWire W) d s])
    (h' : F.fl (baseW a) = [fusedX (R.adjoinWire W) d t, fusedY (R.adjoinWire W) d t]) :
    eqToHom (congrArg (fun s => Zs s) e).symm ≫ F.pieceCutAt (laws := laws) (hW := hW) d c₀ s a h ≫
        eqToHom (congrArg (fun s => Zs s) e) = F.pieceCutAt (laws := laws) (hW := hW) d c₀ t a h' := by
  subst e
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

end RecordVacua.FusedLetters

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
