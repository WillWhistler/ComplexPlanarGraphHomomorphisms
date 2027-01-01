module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftLetterPassage
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedDescent
public import SymPlGH.Evaluation.Odd.Record.ProjCorners
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotPieces
public import SymPlGH.Evaluation.Odd.Record.BendingDensityRead

/-!
# The letter algebras of the pieces and their passages, from the lifts of the neutral ranges

See Lemma 15.17.

The projection and passage fields of a verification input (`LetterFields`): the neutral projections `Q_a` of the
letter algebras of the pieces with their laws, and the supplied passages with the passage laws on the ranges of the
`Q_a` and the projection rule. From the lifts of the neutral ranges (`LiftPassageData`) whose readings are defined
over the field of the record, the descended range projections `P_a` and passages `ρ` (`openedDescent`) give
`Q_a = P_a C_a`, `C_a` the corner of the piece (`projCorner`), and the passages `ρ (Q_a ⊗ 1)`
(`compressPass`): `LetterFields.ofLift`. The readers of the slot pieces are self-adjoint idempotent bimodule maps
(`obimod_slotPieceReader`, `slotPieceReader_idem`, `oadj_slotPieceReader`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {p : ℕ} {base : Fin p → Fin R.letters}

variable (laws) in
/-- **The projection and passage fields of a verification input** (Lemma 15.17): the
neutral projections of the letter algebras of the pieces read by `rd`, self-adjoint idempotent bimodule maps with
range closed under the product, invariant copairing and containing the unit of the piece; the supplied passages with
the passage laws on their ranges and the projection rule. -/
structure LetterFields (rd : R.PieceReaders base) where
  proj : R.LetterProjections base
  proj_bimod : ∀ a, R.OBimod laws (proj a)
  proj_idem : ∀ a, ocomp laws (proj a) (proj a) = proj a
  proj_adj : ∀ a, oadj laws (proj a) = proj a
  proj_mul : ∀ a, ocomp laws (projWord laws proj [a])
      (ocomp laws (letterMul laws a) (projWord laws proj [a, a])) =
    ocomp laws (letterMul laws a) (projWord laws proj [a, a])
  proj_copair : ∀ a, ocomp laws (otensor laws (proj a) (oid laws [base a, R.dual (base a)]))
      (ocomp laws (oadj laws (letterMul laws (base := base) a)) (ocup laws (base a))) =
    ocomp laws (otensor laws (oid laws [base a, R.dual (base a)]) (proj a))
      (ocomp laws (oadj laws (letterMul laws (base := base) a)) (ocup laws (base a)))
  proj_unit : ∀ a, ocomp laws (proj a) (pieceCup laws rd a) = pieceCup laws rd a
  pass : R.Passages base
  passage : PassageLaws laws pass proj
  pass_projSlot : ∀ a c, ocomp laws (passLetter laws pass c [a]) (otensor laws (proj a) (proj c)) =
    ocomp laws (otensor laws (proj c) (proj a)) (passLetter laws pass c [a])

namespace LetterFields

variable (D : LiftPassageData laws base) (hρL : ∀ a b, MatOverL L (Chains.BimCat.mat (D.ρhat a b)))
  (hPL : ∀ a, MatOverL L (Chains.BimCat.mat (D.Phat a)))

/-- The descended range projections of the lifts. -/
def liftP : R.LetterProjections base := fun a => openedDescent laws (D.Phat a) (hPL a)

/-- The descended passages of the lifts. -/
def liftρ : R.Passages base := fun a b => openedDescent laws (D.ρhat a b) (hρL a b)

theorem obimod_liftP (a : Fin p) : R.OBimod laws (liftP D hPL a) := obimod_openedDescent laws _ _

theorem obimod_liftρ (a : Fin p) (b : Fin R.letters) : R.OBimod laws (liftρ D hρL a b) :=
  obimod_openedDescent laws _ _

theorem passageLaws_lift (N : D.Natural) :
    PassageLaws laws (liftρ D hρL) (liftP D hPL) ∧ (∀ a, oadj laws (liftP D hPL a) = liftP D hPL a) ∧
      (∀ a, ocomp laws (liftP D hPL a) (liftP D hPL a) = liftP D hPL a) :=
  D.passageLaws N (obimod_liftρ D hρL) (obimod_liftP D hPL) (fun _ _ => openedHom_openedDescent laws _ _)
    (fun _ => openedHom_openedDescent laws _ _)

variable (snake : R.Snake) (hb : R.StandardBends) (N : D.Natural) {rd : R.PieceReaders base}
  (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (hra : ∀ a, oadj laws (rd a) = rd a)
  (hcomm : ∀ a, ocomp laws (liftP D hPL a) (pieceCorner laws rd a) =
    ocomp laws (pieceCorner laws rd a) (liftP D hPL a))
  (hPm : ∀ a, ocomp laws (projWord laws (liftP D hPL) [a])
      (ocomp laws (letterMul laws a) (projWord laws (liftP D hPL) [a, a])) =
    ocomp laws (letterMul laws a) (projWord laws (liftP D hPL) [a, a]))
  (hPc : ∀ a, ocomp laws (otensor laws (liftP D hPL a) (oid laws [base a, R.dual (base a)]))
      (ocomp laws (oadj laws (letterMul laws (base := base) a)) (ocup laws (base a))) =
    ocomp laws (otensor laws (oid laws [base a, R.dual (base a)]) (liftP D hPL a))
      (ocomp laws (oadj laws (letterMul laws (base := base) a)) (ocup laws (base a))))
  (hPθ : ∀ a, ocomp laws (liftP D hPL a) (pieceCup laws rd a) = pieceCup laws rd a)
  (hnatC : ∀ a b, ocomp laws (liftρ D hρL a b) (otensor laws (pieceCorner laws rd a) (oid laws [b])) =
    ocomp laws (otensor laws (oid laws [b]) (pieceCorner laws rd a)) (liftρ D hρL a b))
  (hslot : ∀ a c, ocomp laws (passLetter laws (liftρ D hρL) c [a])
      (otensor laws (liftP D hPL a) (projCorner laws (liftP D hPL) rd c)) =
    ocomp laws (otensor laws (projCorner laws (liftP D hPL) rd c) (liftP D hPL a))
      (passLetter laws (liftρ D hρL) c [a]))

/-- **The letter passage input of the pieces from the lifts** (Lemma 15.17). -/
def liftInput : LetterPassageInput laws (projCorner laws (liftP D hPL) rd) :=
  D.letterPassageInput laws N (obimod_liftρ D hρL) (obimod_liftP D hPL)
    (fun _ _ => openedHom_openedDescent laws _ _) (fun _ => openedHom_openedDescent laws _ _) rd hrb hnatC hslot

include snake hb N hrb hri hra hcomm hPm hPc hPθ hnatC hslot in
/-- **The projection and passage fields from the lifts of the neutral ranges** (Lemma 15.17): `Q_a = P_a C_a` and the
passages `ρ (Q_a ⊗ 1)`, for range projections `P_a` commuting with the corners of the pieces, closed under the product,
with invariant copairing and fixing the units of the pieces, and passages `ρ` passing the corners with the projection
rule at the slots. -/
def ofLift : LetterFields laws rd where
  proj := projCorner laws (liftP D hPL) rd
  proj_bimod := projCorner_bimod (obimod_liftP D hPL) hrb
  proj_idem := projCorner_idem snake hrb hri (passageLaws_lift D hρL hPL N).2.2 hcomm
  proj_adj := projCorner_adj snake hb hrb hra (passageLaws_lift D hρL hPL N).2.1 hcomm
  proj_mul := projCorner_mul snake hrb hri (obimod_liftP D hPL) hPm hcomm
  proj_copair := projCorner_copair snake hb hrb hra (obimod_liftP D hPL) hPc hcomm
  proj_unit := projCorner_unit snake hrb hri hPθ
  pass := compressPass laws (liftρ D hρL) (projCorner laws (liftP D hPL) rd)
  passage := (liftInput D hρL hPL N hrb hnatC hslot).passageLaws (projCorner_bimod (obimod_liftP D hPL) hrb)
    (projCorner_idem snake hrb hri (passageLaws_lift D hρL hPL N).2.2 hcomm)
    (projCorner_adj snake hb hrb hra (passageLaws_lift D hρL hPL N).2.1 hcomm)
  pass_projSlot := (liftInput D hρL hPL N hrb hnatC hslot).passProjSlot
    (projCorner_bimod (obimod_liftP D hPL) hrb) (projCorner_idem snake hrb hri (passageLaws_lift D hρL hPL N).2.2 hcomm)

end LetterFields

section SlotReaders

variable (R) in
/-- The reader of a slot piece is a bimodule map (Lemma 15.17). -/
theorem obimod_slotPieceReader (laws : R.Laws) (q : Fin R.slotPieces) : R.OBimod laws (R.slotPieceReader laws q) :=
  obimod_readerOfSlot laws _

variable (R) in
/-- The reader of a slot piece is idempotent (Lemma 15.17). -/
theorem slotPieceReader_idem (laws : R.Laws) (q : Fin R.slotPieces) :
    ocomp laws (R.slotPieceReader laws q) (R.slotPieceReader laws q) = R.slotPieceReader laws q :=
  readerOfSlot_idem laws _

variable (R) in
/-- The reader of a slot piece is self-adjoint (Lemma 15.17). -/
theorem oadj_slotPieceReader (laws : R.Laws) (q : Fin R.slotPieces) :
    oadj laws (R.slotPieceReader laws q) = R.slotPieceReader laws q :=
  oadj_readerOfSlot laws _

end SlotReaders

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
