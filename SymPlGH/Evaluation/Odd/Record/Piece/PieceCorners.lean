module

public import SymPlGH.Evaluation.Odd.Record.LetterRightAdjoint
public import SymPlGH.Evaluation.Odd.Record.LetterLawsWords

/-!
# The neutral projections of the pieces: the corners at the states of their readers

Lemma 15.17 (the letter algebra of a piece is the range of a self-adjoint projection,
closed under the product), Lemma 15.17 (`H_Y = Y Y^v` for the selected piece `Y`, with unit `id_Y`).

For readers `Θ_a` of the pieces, the neutral projection of the letter algebra `[base a, (base a)^v]` of the piece `a`
is the corner at the state `θ_a = (Θ_a ⊗ 1) η` of its reader (`pieceCup`): `Q_a = L_θ R_θ`, `x ↦ θ_a x θ_a`
(`pieceCorner`), whose range is `H_Y = Y Y^v` for the selected piece `Y = Θ_a Y_{base a}`. When the readers are
self-adjoint idempotent bimodule maps, the corners satisfy, with standard bends, the laws of the fields `proj_bimod`,
`proj_idem`, `proj_adj`, `proj_mul`, `proj_copair` and `proj_unit` of a verification input (`pieceCorner_bimod`,
`pieceCorner_idem`, `pieceCorner_adj`, `pieceCorner_mul`, `pieceCorner_copair`, `pieceCorner_unit`), and the letter
algebras lie on the pieces in the form of `VerLetters.OnPieces` (`pieceCorner_onPieces`). The readers of a record
(`oreader`) are such maps (`obimod_oreader`, `oadj_oreader`, `oreader_mul`), and so is the identity of a letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {p : ℕ} {base : Fin p → Fin R.letters}

variable (laws) in
/-- **The neutral projection of a piece** (Lemma 15.17): the corner of the letter algebra of its
letter at the state `(Θ_a ⊗ 1) η` of its reader. -/
def pieceCorner (rd : R.PieceReaders base) : R.LetterProjections base :=
  fun a => letterCorner laws (base a) (pieceCup laws rd a)

variable {rd : R.PieceReaders base}

/-- The corner of a piece at a bimodule reader is a bimodule map. -/
theorem pieceCorner_bimod (hrb : ∀ a, R.OBimod laws (rd a)) (a : Fin p) :
    R.OBimod laws (pieceCorner laws rd a) :=
  obimod_letterCorner (obimod_bent (hrb a))

/-- **The neutral projection of a piece is idempotent**. -/
theorem pieceCorner_idem (snake : R.Snake) (hrb : ∀ a, R.OBimod laws (rd a))
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (a : Fin p) :
    ocomp laws (pieceCorner laws rd a) (pieceCorner laws rd a) = pieceCorner laws rd a :=
  letterCorner_idem (obimod_bent (hrb a)) (stateMul_bent_self snake (hrb a) (hri a))

/-- **The neutral projection of a piece is self-adjoint** (standard bends). -/
theorem pieceCorner_adj (snake : R.Snake) (hb : R.StandardBends) (hrb : ∀ a, R.OBimod laws (rd a))
    (hra : ∀ a, oadj laws (rd a) = rd a) (a : Fin p) :
    oadj laws (pieceCorner laws rd a) = pieceCorner laws rd a :=
  oadj_letterCorner snake hb (obimod_bent (hrb a)) (physReflect_bent snake (hrb a) (hra a))

/-- **The neutral projection of a piece fixes the unit of its letter algebra**: `Q_a θ_a = θ_a`. -/
theorem pieceCorner_unit (snake : R.Snake) (hrb : ∀ a, R.OBimod laws (rd a))
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (a : Fin p) :
    ocomp laws (pieceCorner laws rd a) (pieceCup laws rd a) = pieceCup laws rd a :=
  letterCorner_self (obimod_bent (hrb a)) (stateMul_bent_self snake (hrb a) (hri a))

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
