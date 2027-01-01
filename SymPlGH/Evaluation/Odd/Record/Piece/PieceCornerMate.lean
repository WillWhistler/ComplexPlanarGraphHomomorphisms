module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceCorners

/-!
# The neutral projection of a piece is its reader on the letter and the mate on the dual letter

Lemma 15.17 (the reader and its adjoint are actual, and its mate on the dual pair is obtained by bending
through the cup of the pair; `H_Y = Y Y^v`), Theorem 15.20 (the density at a completed leaf, by the readers of
Lemma 15.17 applied to its physical outputs, the genuine dual readers on duals).

For a map `Θ` on a letter `b` with bend `θ = (Θ ⊗ 1) η` (`letterBend`), right multiplication by `θ` in the letter
algebra `[b, b^v]` is the mate of `Θ` on the dual letter: `R_θ = 1 ⊗ Θ^∨` with
`Θ^∨ = (cap ⊗ 1)(1 ⊗ Θ ⊗ 1)(1 ⊗ cup)` (`physRMul_bent`, from the product `μ = 1 ⊗ cap ⊗ 1` and the definition of
the mate `mateLetter`). With `L_θ = Θ ⊗ 1` (`physLMul_bent`), the neutral projection of a piece is
`Q_a = Θ_a ⊗ Θ_a^∨` (`pieceCorner_eq_otensor_mate`). So a state on a word of letter algebras fixed by the readers of
its letters and their mates on the dual letters is compressed by the projections of the pieces
(`compressed_pieceCorner_of_mates`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

variable (laws) in
/-- **The bend of a map on a letter**: the state `(Θ ⊗ 1) η` of the letter algebra `[b, b^v]` (for a reader of a
piece, the unit `pieceCup` of its letter algebra). -/
def letterBend (b : Fin R.letters) (Θ : R.OMap [b] [b]) : R.OMap [] [b, R.dual b] :=
  ocomp laws (otensor laws Θ (oid laws [R.dual b])) (ocup laws b)

variable (laws) in
/-- The mate of a map on a letter is left linear. -/
theorem leftLinear_mateLetter (b : Fin R.letters) (Θ : R.OMap [b] [b]) : R.LeftLinear (mateLetter laws b Θ) := by
  have hA : R.LeftLinear (ocast R (u' := [R.dual b] ++ ([b] ++ [R.dual b])) (v' := [] ++ [R.dual b]) (by simp) rfl
      (otensor laws (ocap laws b) (oid laws [R.dual b]))) := leftLinear_ocast _ _ (leftLinear_otensor laws _ _)
  exact leftLinear_ocast (List.append_nil _) (List.nil_append _) (R.leftLinear_compNode laws hA _)

/-- The mate of a map on a letter, without the transports of its words: `Θ^∨ = (cap ⊗ 1)(1 ⊗ θ)` for the bend
`θ = (Θ ⊗ 1) η`. -/
theorem heq_mateLetter_bent {b : Fin R.letters} {Θ : R.OMap [b] [b]} (hΘ : R.OBimod laws Θ) :
    HEq (mateLetter laws b Θ)
      (ocomp laws (otensor laws (ocap laws b) (oid laws [R.dual b]))
        (otensor laws (oid laws [R.dual b]) (letterBend laws b Θ) :
          R.OMap ([R.dual b] ++ []) ([R.dual b] ++ [b, R.dual b]))) := by
  have hΘ1 : R.OBimod laws (otensor laws Θ (oid laws [R.dual b])) := obimod_otensor hΘ (obimod_oid laws _)
  have s2 := (oid_otensor_ocomp (otensor laws Θ (oid laws [R.dual b])) (ocup laws b) hΘ1 [R.dual b]).symm
  unfold mateLetter
  refine (heq_ocast _ _ _).trans ?_
  refine (heq_ocomp rfl (by simp) rfl (heq_ocast _ _ _)
    ((heq_ocomp rfl rfl rfl HEq.rfl (heq_ocast _ _ _)).trans (heq_of_eq s2))).trans ?_
  exact HEq.rfl

/-- **Right multiplication by the bend of a map is its mate on the dual letter**: `R_{(Θ ⊗ 1) η} = 1 ⊗ Θ^∨`. -/
theorem physRMul_bent {b : Fin R.letters} {Θ : R.OMap [b] [b]} (hΘ : R.OBimod laws Θ) :
    physRMul laws b (letterBend laws b Θ) = otensor laws (oid laws [b]) (mateLetter laws b Θ) := by
  have hcap : R.OBimod laws (otensor laws (ocap laws b) (oid laws [R.dual b])) :=
    obimod_otensor (obimod_ocap laws b) (obimod_oid laws _)
  apply eq_of_heq
  have e1 : HEq (otensor laws (oid laws [b, R.dual b]) (letterBend laws b Θ))
      (otensor laws (oid laws [b]) (otensor laws (oid laws [R.dual b]) (letterBend laws b Θ))) := by
    refine HEq.trans ?_ (heq_otensor_assoc _ _ _)
    exact heq_otensor (by simp) (by simp) rfl rfl (heq_of_eq (otensor_oid_oid laws [b] [R.dual b])).symm HEq.rfl
  have hμ : HEq (physMul laws b) (otensor laws (oid laws [b]) (otensor laws (ocap laws b) (oid laws [R.dual b]))) :=
    heq_of_eq (otensor_cap_eq_physMul laws b).symm
  have e2 : HEq (physRMul laws b (letterBend laws b Θ))
      (ocomp laws (otensor laws (oid laws [b]) (otensor laws (ocap laws b) (oid laws [R.dual b])))
        (otensor laws (oid laws [b]) (otensor laws (oid laws [R.dual b]) (letterBend laws b Θ)) :
          R.OMap ([b] ++ ([R.dual b] ++ [])) ([b] ++ ([R.dual b] ++ [b, R.dual b])))) := by
    unfold physRMul
    exact heq_ocomp (by simp) (by simp) (by simp) hμ e1
  refine e2.trans ?_
  have e3 := (oid_otensor_ocomp (otensor laws (ocap laws b) (oid laws [R.dual b]))
    (otensor laws (oid laws [R.dual b]) (letterBend laws b Θ) :
      R.OMap ([R.dual b] ++ []) ([R.dual b] ++ [b, R.dual b])) hcap [b]).symm
  exact (heq_of_eq e3).trans (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl (heq_mateLetter_bent hΘ).symm)

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}

/-- **The neutral projection of a piece is its reader with the mate**: `Q_a = Θ_a ⊗ Θ_a^∨` (Section 15). -/
theorem pieceCorner_eq_otensor_mate (snake : R.Snake) (hrb : ∀ a, R.OBimod laws (rd a)) (a : Fin p) :
    pieceCorner laws rd a = otensor laws (rd a) (mateLetter laws (base a) (rd a)) := by
  show ocomp laws (physLMul laws (base a) (letterBend laws (base a) (rd a)))
    (physRMul laws (base a) (letterBend laws (base a) (rd a))) = _
  have hL : physLMul laws (base a) (letterBend laws (base a) (rd a)) =
      otensor laws (rd a) (oid laws [R.dual (base a)]) :=
    physLMul_bent snake (hrb a)
  rw [physRMul_bent (hrb a), hL]
  exact (otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _)).trans
    (by rw [ocomp_oid_right, ocomp_oid_left laws _ (leftLinear_mateLetter laws _ _)])

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
