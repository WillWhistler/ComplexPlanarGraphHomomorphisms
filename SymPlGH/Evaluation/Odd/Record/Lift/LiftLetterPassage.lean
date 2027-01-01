module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftPassageLaws
public import SymPlGH.Evaluation.Odd.Record.ProjCorners

/-!
# The letter passage input of the pieces from the lifts of the neutral ranges

Lemma 15.17 (the half-passages of the bundles), Lemmas 15.16 and 15.17 (the projection rule), Lemma 15.17 (the letter
algebra `H_Y`, the range of the total-grade-zero projector inside `Y Y^v`).

Opened maps `ρ`, `P` reading as the half-passages and the range projections of the lifts of the neutral ranges
(`LiftPassageData`) satisfy the passage laws, with `P` a self-adjoint idempotent (`LiftPassageData.passageLaws`). With
the letter algebras of the pieces cut by `P` (`projCorner`), a passage of the neutral range passes the letter algebra
of a piece as soon as it passes the corner of the piece (`natural_projCorner`), and the letter passage input of the
pieces follows (`LiftPassageData.letterPassageInput`), its passages being the compressions of `ρ` to the letter
algebras of the pieces (`LetterPassageInput.passageLaws`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {p : ℕ} {base : Fin p → Fin R.letters}

/-- **A passage of the neutral range passing the corner of a piece passes its letter algebra**: if
`ρ (P ⊗ 1) = ρ`, `ρ ρ^* = 1 ⊗ P`, `ρ^* ρ = P ⊗ 1` and `ρ (C ⊗ 1) = (1 ⊗ C) ρ`, then `ρ (PC ⊗ 1) = (1 ⊗ PC) ρ`. -/
theorem natural_projCorner {π : R.Passages base} {P : R.LetterProjections base} {rd : R.PieceReaders base}
    (h : PassageLaws laws π P) (hPb : ∀ a, R.OBimod laws (P a)) (hrb : ∀ a, R.OBimod laws (rd a))
    (hnatC : ∀ a b, ocomp laws (π a b) (otensor laws (pieceCorner laws rd a) (oid laws [b])) =
      ocomp laws (otensor laws (oid laws [b]) (pieceCorner laws rd a)) (π a b)) (a : Fin p) (b : Fin R.letters) :
    ocomp laws (π a b) (otensor laws (projCorner laws P rd a) (oid laws [b])) =
      ocomp laws (otensor laws (oid laws [b]) (projCorner laws P rd a)) (π a b) := by
  have hC := pieceCorner_bimod (laws := laws) hrb a
  -- `(1 ⊗ P) π = π`
  have hPπ : ocomp laws (otensor laws (oid laws [b]) (P a)) (π a b) = π a b := by
    rw [← h.unitary_right a b, ← ocomp_assoc, h.unitary_left a b, ← h.proj a b]
  unfold projCorner
  rw [otensor_ocomp_oid _ _ hC, ocomp_assoc, ← h.proj a b, oid_otensor_ocomp _ _ (hPb a) ([b]), hnatC a b,
    ← ocomp_assoc, ← hnatC a b, ocomp_assoc, hPπ]

variable (laws) in
/-- **The letter passage input of the pieces from the lifts of the neutral ranges** (Section 15):
`ρ`, `P` reading as the passages and range projections of the lifts, the corner of every piece passed
by `ρ`, and the projection rule for the letter algebras of the pieces. -/
def LiftPassageData.letterPassageInput (D : LiftPassageData laws base) (N : D.Natural) {ρ : R.Passages base}
    {P : R.LetterProjections base} (hρb : ∀ a b, R.OBimod laws (ρ a b)) (hPb : ∀ a, R.OBimod laws (P a))
    (hρ : ∀ a b, R.openedHom laws (ρ a b) (hρb a b) = D.ρhat a b)
    (hP : ∀ a, R.openedHom laws (P a) (hPb a) = D.Phat a) (rd : R.PieceReaders base)
    (hrb : ∀ a, R.OBimod laws (rd a))
    (hnatC : ∀ a b, ocomp laws (ρ a b) (otensor laws (pieceCorner laws rd a) (oid laws [b])) =
      ocomp laws (otensor laws (oid laws [b]) (pieceCorner laws rd a)) (ρ a b))
    (hslot : ∀ a c, ocomp laws (passLetter laws ρ c [a]) (otensor laws (P a) (projCorner laws P rd c)) =
      ocomp laws (otensor laws (projCorner laws P rd c) (P a)) (passLetter laws ρ c [a])) :
    LetterPassageInput laws (projCorner laws P rd) where
  ρ := ρ
  P := P
  passage := (D.passageLaws N hρb hPb hρ hP).1
  P_bimod := hPb
  P_adj := (D.passageLaws N hρb hPb hρ hP).2.1
  le := projCorner_le (D.passageLaws N hρb hPb hρ hP).2.2
  natural_piece := natural_projCorner (D.passageLaws N hρb hPb hρ hP).1 hPb hrb hnatC
  projSlot := hslot

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
