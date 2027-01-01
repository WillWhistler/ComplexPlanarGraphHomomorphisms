module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceCorners

/-!
# The letter algebra of a piece as the range of a projection inside its corner

Lemma 15.17 (the total-grade-zero projection).

Let `P_a` be a projection of the letter algebra `[base a, (base a)^v]` with the laws of a letter algebra (a
self-adjoint idempotent bimodule map whose range is closed under the product and which leaves the copairing invariant),
commuting with the corner `Q_a` of the piece (`pieceCorner`) and fixing the unit `θ_a` of the piece. Then
`P_a Q_a` (`projCorner`) has all the laws of the field `proj` of a verification input: bimodule, idempotent,
self-adjoint, closed under the product, copairing-invariant, fixing `θ_a`, lying on the piece, and below `P_a`. The
product and the copairing pass to products of commuting projections with these laws (`ocomp_physMul_closed`,
`ocomp_copair`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

section Letter

variable {b : Fin R.letters} {A B : R.OMap [b, R.dual b] [b, R.dual b]}

/-- **The product of commuting projections closed under the product of the letter algebra is closed under it.** -/
theorem ocomp_physMul_closed (hA : R.OBimod laws A) (hB : R.OBimod laws B) (hAB : ocomp laws A B = ocomp laws B A)
    (mA : ocomp laws A (ocomp laws (physMul laws b) (otensor laws A A)) =
      ocomp laws (physMul laws b) (otensor laws A A))
    (mB : ocomp laws B (ocomp laws (physMul laws b) (otensor laws B B)) =
      ocomp laws (physMul laws b) (otensor laws B B)) :
    ocomp laws (ocomp laws A B) (ocomp laws (physMul laws b) (otensor laws (ocomp laws A B) (ocomp laws A B))) =
      ocomp laws (physMul laws b) (otensor laws (ocomp laws A B) (ocomp laws A B)) := by
  have eA : otensor laws (ocomp laws A B) (ocomp laws A B) = ocomp laws (otensor laws A A) (otensor laws B B) :=
    (otensor_ocomp_obimod laws A A B B hB hA).symm
  have eB : otensor laws (ocomp laws A B) (ocomp laws A B) = ocomp laws (otensor laws B B) (otensor laws A A) := by
    rw [hAB]
    exact (otensor_ocomp_obimod laws B B A A hA hB).symm
  have fA : ocomp laws A (ocomp laws (physMul laws b) (otensor laws (ocomp laws A B) (ocomp laws A B))) =
      ocomp laws (physMul laws b) (otensor laws (ocomp laws A B) (ocomp laws A B)) := by
    rw [eA, ocomp_assoc laws (physMul laws b), ocomp_assoc laws A, mA]
  have fB : ocomp laws B (ocomp laws (physMul laws b) (otensor laws (ocomp laws A B) (ocomp laws A B))) =
      ocomp laws (physMul laws b) (otensor laws (ocomp laws A B) (ocomp laws A B)) := by
    rw [eB, ocomp_assoc laws (physMul laws b), ocomp_assoc laws B, mB]
  rw [← ocomp_assoc, fB, fA]

/-- **The product of commuting projections leaving the copairing invariant leaves it invariant.** -/
theorem ocomp_copair (hA : R.OBimod laws A) (hB : R.OBimod laws B) (hAB : ocomp laws A B = ocomp laws B A)
    (cA : ocomp laws (otensor laws A (oid laws [b, R.dual b])) (physCopair laws b) =
      ocomp laws (otensor laws (oid laws [b, R.dual b]) A) (physCopair laws b))
    (cB : ocomp laws (otensor laws B (oid laws [b, R.dual b])) (physCopair laws b) =
      ocomp laws (otensor laws (oid laws [b, R.dual b]) B) (physCopair laws b)) :
    ocomp laws (otensor laws (ocomp laws A B) (oid laws [b, R.dual b])) (physCopair laws b) =
      ocomp laws (otensor laws (oid laws [b, R.dual b]) (ocomp laws A B)) (physCopair laws b) := by
  have x1 : ocomp laws (otensor laws A (oid laws [b, R.dual b])) (otensor laws (oid laws [b, R.dual b]) B) =
      ocomp laws (otensor laws (oid laws [b, R.dual b]) B) (otensor laws A (oid laws [b, R.dual b])) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _),
      otensor_ocomp_obimod laws _ _ _ _ hA hB, ocomp_oid_right, ocomp_oid_left laws _ hA.1,
      ocomp_oid_left laws _ hB.1, ocomp_oid_right]
  rw [otensor_ocomp_oid _ _ hB, ← ocomp_assoc, cB, ocomp_assoc, x1, ← ocomp_assoc, cA, ocomp_assoc,
    ← oid_otensor_ocomp _ _ hB, hAB]

end Letter

variable {p : ℕ} {base : Fin p → Fin R.letters}

variable (laws) in
/-- **The letter algebra of a piece cut by a projection**: `P_a Q_a` with the corner `Q_a` of the piece (Lemma 15.17:
the range of the total-grade-zero projector inside `Y Y^v`). -/
def projCorner (P : R.LetterProjections base) (rd : R.PieceReaders base) : R.LetterProjections base :=
  fun a => ocomp laws (P a) (pieceCorner laws rd a)

variable {P : R.LetterProjections base} {rd : R.PieceReaders base}

/-- The projected corner of a piece is a bimodule map. -/
theorem projCorner_bimod (hPb : ∀ a, R.OBimod laws (P a)) (hrb : ∀ a, R.OBimod laws (rd a)) (a : Fin p) :
    R.OBimod laws (projCorner laws P rd a) :=
  obimod_ocomp (hPb a) (pieceCorner_bimod hrb a)

/-- Given a snake, idempotent bimodule readers and idempotent projections commuting with the piece
    corners, the projected corner is idempotent. -/
theorem projCorner_idem (snake : R.Snake) (hrb : ∀ a, R.OBimod laws (rd a))
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (hPi : ∀ a, ocomp laws (P a) (P a) = P a)
    (hcomm : ∀ a, ocomp laws (P a) (pieceCorner laws rd a) = ocomp laws (pieceCorner laws rd a) (P a)) (a : Fin p) :
    ocomp laws (projCorner laws P rd a) (projCorner laws P rd a) = projCorner laws P rd a := by
  unfold projCorner
  rw [← ocomp_assoc, ocomp_assoc laws (pieceCorner laws rd a), ← hcomm a, ← ocomp_assoc, ocomp_assoc laws (P a),
    hPi a, pieceCorner_idem snake hrb hri a]

/-- Given a snake and standard bends, self-adjoint bimodule readers and self-adjoint projections
    commuting with the piece corners, the projected corner is self-adjoint. -/
theorem projCorner_adj (snake : R.Snake) (hb : R.StandardBends) (hrb : ∀ a, R.OBimod laws (rd a))
    (hra : ∀ a, oadj laws (rd a) = rd a) (hPa : ∀ a, oadj laws (P a) = P a)
    (hcomm : ∀ a, ocomp laws (P a) (pieceCorner laws rd a) = ocomp laws (pieceCorner laws rd a) (P a)) (a : Fin p) :
    oadj laws (projCorner laws P rd a) = projCorner laws P rd a := by
  unfold projCorner
  rw [oadj_ocomp, pieceCorner_adj snake hb hrb hra a, hPa a, hcomm a]

/-- **The letter algebra of a piece cut by `P` is closed under the product**, in the form of the field `proj_mul`. -/
theorem projCorner_mul (snake : R.Snake) (hrb : ∀ a, R.OBimod laws (rd a))
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (hPb : ∀ a, R.OBimod laws (P a))
    (hPm : ∀ a, ocomp laws (projWord laws P [a]) (ocomp laws (letterMul laws a) (projWord laws P [a, a])) =
      ocomp laws (letterMul laws a) (projWord laws P [a, a]))
    (hcomm : ∀ a, ocomp laws (P a) (pieceCorner laws rd a) = ocomp laws (pieceCorner laws rd a) (P a)) (a : Fin p) :
    ocomp laws (projWord laws (projCorner laws P rd) [a])
        (ocomp laws (letterMul laws a) (projWord laws (projCorner laws P rd) [a, a])) =
      ocomp laws (letterMul laws a) (projWord laws (projCorner laws P rd) [a, a]) := by
  have hm := hPm a
  rw [projWord_letter _ a (hPb a), projWord_letterPair _ a (hPb a), letterMul_eq_physMul] at hm
  rw [projWord_letter _ a (projCorner_bimod hPb hrb a), projWord_letterPair _ a (projCorner_bimod hPb hrb a),
    letterMul_eq_physMul]
  exact ocomp_physMul_closed (hPb a) (pieceCorner_bimod hrb a) (hcomm a) hm
    (letterCorner_mul (obimod_bent (hrb a)) (stateMul_bent_self snake (hrb a) (hri a)))

/-- **The letter algebra of a piece cut by `P` leaves the copairing invariant**, in the form of the field
`proj_copair`. -/
theorem projCorner_copair (snake : R.Snake) (hb : R.StandardBends) (hrb : ∀ a, R.OBimod laws (rd a))
    (hra : ∀ a, oadj laws (rd a) = rd a) (hPb : ∀ a, R.OBimod laws (P a))
    (hPc : ∀ a, ocomp laws (otensor laws (P a) (oid laws [base a, R.dual (base a)]))
        (ocomp laws (oadj laws (letterMul laws (base := base) a)) (ocup laws (base a))) =
      ocomp laws (otensor laws (oid laws [base a, R.dual (base a)]) (P a))
        (ocomp laws (oadj laws (letterMul laws (base := base) a)) (ocup laws (base a))))
    (hcomm : ∀ a, ocomp laws (P a) (pieceCorner laws rd a) = ocomp laws (pieceCorner laws rd a) (P a)) (a : Fin p) :
    ocomp laws (otensor laws (projCorner laws P rd a) (oid laws [base a, R.dual (base a)]))
        (ocomp laws (oadj laws (letterMul laws (base := base) a)) (ocup laws (base a))) =
      ocomp laws (otensor laws (oid laws [base a, R.dual (base a)]) (projCorner laws P rd a))
        (ocomp laws (oadj laws (letterMul laws (base := base) a)) (ocup laws (base a))) := by
  have hc := hPc a
  rw [letterMul_eq_physMul] at hc
  rw [letterMul_eq_physMul]
  exact ocomp_copair (hPb a) (pieceCorner_bimod hrb a) (hcomm a) hc
    (letterCorner_copair snake hb (obimod_bent (hrb a)) (physReflect_bent snake (hrb a) (hra a)))

/-- **The letter algebra of a piece cut by `P` contains its unit** when `P` fixes it: `P_a Q_a θ_a = θ_a`. -/
theorem projCorner_unit (snake : R.Snake) (hrb : ∀ a, R.OBimod laws (rd a))
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (hPθ : ∀ a, ocomp laws (P a) (pieceCup laws rd a) = pieceCup laws rd a)
    (a : Fin p) : ocomp laws (projCorner laws P rd a) (pieceCup laws rd a) = pieceCup laws rd a := by
  unfold projCorner
  rw [← ocomp_assoc, pieceCorner_unit snake hrb hri a, hPθ a]

/-- **The letter algebra of a piece cut by `P` lies below `P`**: the field `le` of a letter passage input. -/
theorem projCorner_le (hPi : ∀ a, ocomp laws (P a) (P a) = P a) (a : Fin p) :
    ocomp laws (P a) (projCorner laws P rd a) = projCorner laws P rd a := by
  unfold projCorner
  rw [ocomp_assoc, hPi a]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
