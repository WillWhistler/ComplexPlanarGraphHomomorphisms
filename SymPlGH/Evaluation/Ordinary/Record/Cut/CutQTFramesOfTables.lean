module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQTSlotFramesOf
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQTFrameOf
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQCupSectorsOf
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The T-frames and the tables of type Q over every split from the tables of the roles at the cut

See Lemma 17.27.

At split data at the cut, slot frames with sectors whose tables of the roles and of the readers are their strand
matrices and whose atoms without a carrier vanish at the twist one (`CutQTSlotTablesAt`) give the slot frames of the
T-frames (`CutQTRoleTables.frames`). So these tables at every split (`CutQTSlotTablesExist`) give the slot frames at
every split (`cutQTSlotFramesExist_of_tables`), the T-frames through their alphabet data and inputs
(`cutQTFramesExist_of_tables`), and with the sectors of the cups (`cut_q_cup_sectors_exist`) the tables of type Q over
every split (`cutQTablesOverSplit_of_tables`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Record
open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open SymPlGH.Algebra.Super (gradingOp)
open Matrix
open scoped Matrix Kronecker BigOperators

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fGy CutRecordCore.dGy
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.aG
attribute [local instance] CutRecordCore.fBlk CutRecordCore.dBlk CutRecordCore.nB CutRecordCore.nD
attribute [local instance] CutQCoords.dec CutQCoords.grp CutQCoords.deq CutQCoords.nz

section Over

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordInputs T) (hμ : I.μ = 2)
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (G : CutQGauge I hμ R)

open scoped Notation.PRo Notation.PσL SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.PSig_2
  Notation.BF Notation.HQ Notation.GG Notation.PΦ_2 Notation.HS Notation.PEx_2 Notation.PGr_2

variable {I hμ R G} (d : CutQSplitDataG I hμ R G)

open scoped Notation.CC Notation.LAW_TAB

/-- **Slot frames whose tables at the cut are the strand matrices** (the inputs of `CutQTRoleTables.frames`): slot
frames `frL`, `frRL`, `plainML` with sectors `secF`, `secR` whose tables of the roles and of the readers of the sort
letters are their strand matrices, the tables of the atoms without a carrier vanishing at the twist one. -/
def CutQTSlotTablesAt : Prop :=
  ∃ (frL : Slot Lf.period (physTables T R).letters (physTables T R).signature.coupons → Fin I.D → Fin I.D → Fin I.D →
    I.J₀ → Matrix (Fin (CC).k) (Fin (CC).k) R.L.K)
    (frRL : Slot Lf.period (physTables T R).letters (physTables T R).signature.coupons → Fin I.D → I.Gl → I.J₀ →
    Matrix (Fin (CC).k) (Fin (CC).k) R.L.K)
    (plainML : Slot Lf.period (physTables T R).letters (physTables T R).signature.coupons → I.J₀ →
    Matrix (Fin (CC).sd) (Fin (CC).sd) R.L.K)
    (secF : Slot Lf.period (physTables T R).letters (physTables T R).signature.coupons → Fin I.D → Fin I.D → Fin I.D →
    I.J₀ → Fin (CC).k × Fin (CC).k → Fin 2)
    (secR : Slot Lf.period (physTables T R).letters (physTables T R).signature.coupons → Fin I.D → I.Gl → I.J₀ →
    Fin (CC).k × Fin (CC).k → Fin 2),
    CutQTRoleTables d frL frRL plainML secF secR ∧
      ∀ (G' : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G')) → Fin I.D) (a : RefAtom PSig)
        (p : Path I.J₀ ((PSig).input a.1)) (q : Path I.J₀ ((PSig).output a.1)),
        xFlagC PRo (physRoleOf T R) a.1 = none → LAW G' t a p q → TAB G' t a p q 1 = 0

/-- **The slot frames of the T-frames at the cut from the tables of the roles.** -/
theorem cutQTSlotFrames_nonempty_of_tables (h : CutQTSlotTablesAt d) : Nonempty (CutQTSlotFrames d) := by
  obtain ⟨frL, frRL, plainML, secF, secR, H, hone⟩ := h
  exact ⟨H.frames hone⟩

end Over

section Exist

/-- **Slot frames whose tables at the cut are the strand matrices exist at every split** (`CutQTSlotTablesAt`). -/
def CutQTSlotTablesExist : Prop :=
  ∀ {q : ℕ} {P : Presentation q}
    {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
    {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
    {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
    {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
    (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T) (hμ : I.μ = 2) {extra : Finset ℂ}
    (R : PhysRecordField P (physCover T extra)) (G : CutQGauge I hμ R) (d : CutQSplitDataG I hμ R G),
    CutQTSlotTablesAt d

/-- **The slot frames of T-frames of type Q exist at every split** from the tables of the roles at the cut. -/
theorem cutQTSlotFramesExist_of_tables (h : CutQTSlotTablesExist) : CutQTSlotFramesExist := by
  intro q P Lf hdiag scale frt r₀ hr₀ hrh₀ hW₀ _ T I hμ extra R G d
  exact cutQTSlotFrames_nonempty_of_tables d (h T I hμ R G d)

/-- **T-frames of type Q exist at every split** from the tables of the roles at the cut, through the alphabet data
(`cutQTAlphabetDataExist_of`) and the inputs of the T-frames (`cutQTFrameInputsExist_of`). -/
theorem cutQTFramesExist_of_tables (h : CutQTSlotTablesExist) : CutQTFramesExist :=
  cutQTFramesExist_of (cutQTFrameInputsExist_of (cutQTAlphabetDataExist_of (cutQTSlotFramesExist_of_tables h)))

/-- **The tables of type Q exist over every split** from the tables of the roles at the cut, with the sectors of the
cups (`cut_q_cup_sectors_exist`). -/
theorem cutQTablesOverSplit_of_tables (h : CutQTSlotTablesExist) : CutQTablesOverSplit :=
  cutQTablesOverSplit_of cut_q_cup_sectors_exist (cutQTFramesExist_of_tables h)

end Exist

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
