module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQSplitData
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutAssemblyQExists

/-!
# The data of type Q at the cut from the split data and the tables

Lemmas 17.26 and 17.27 (the blocks of type Q).

The data of the bit split of type Q at the cut (`CutQSplitData`) give the coordinates `cutQCoordsOf` and the split
`cutQSplitAt` (`CutQSplitData.coords`, `CutQSplitData.split`). So the data of type Q exist (`CutQDataExists`) when
every gauge of type Q at the cut carries split data (`CutQSplitDataExist`) and the tables of type Q exist over every
such split (`CutQTablesOverSplit`) (`cutQDataExists_of_split`).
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

section Data

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.fJ CutRecordCore.dJ
  CutRecordCore.aG CutRecordCore.nD CutRecordCore.fGy CutRecordCore.dGy CutRecordCore.nB CutRecordCore.fBlk
  CutRecordCore.dBlk
attribute [local instance] CutQCoords.grp CutQCoords.deq CutQCoords.nz CutQTables.nzR CutQTables.nzT

/-- **Every gauge of type Q at the cut carries split data** on a record field covering the assembly, from the twists
of the odd generator and the bit laws of the coupon maps at it. -/
def CutQSplitDataExist : Prop :=
  ∀ {q : ℕ} {P : Presentation q}
    {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
    {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
    {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
    {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
    (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T) (hμ : I.μ = 2) {extra : Finset ℂ}
    (R : PhysRecordField P (physCover T extra)) (G : CutQGauge I hμ R), CutQEntries I R G.V →
    ∀ (s : LineLetter Lf.period → ∀ a : I.J₀, I.Rg.Idx (.letter qStrandL) a a → ℂ)
      (φ : Bool → Bool → ∀ a : I.J₀, I.Rg.Idx (.letter qStrandL) a a → ℂ),
      CutQTwists I hμ s φ → CutQBitLaws I hμ s φ →
      Nonempty (CutQSplitData I.toCutRecordCore R G.gauge.toCutGaugeQ I.C (cutOpsB I.toCutPalData) I.hO
        I.toCutPalData.RQl (RQl_rRealB I.toCutPalData) I.RQ (RQ_rRealB I.toCutPalData)
        (rReal_zero_cutPalB I.toCutPalData) I.e)

/-- **The tables of type Q exist over every split from split data** at the cut (the tables with the label data of the
printed templates, `CutQTables`). -/
def CutQTablesOverSplit : Prop :=
  ∀ {q : ℕ} {P : Presentation q}
    {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
    {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
    {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
    {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
    (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T) (hμ : I.μ = 2) {extra : Finset ℂ}
    (R : PhysRecordField P (physCover T extra)) (G : CutQGauge I hμ R), CutQEntries I R G.V →
    ∀ (s : LineLetter Lf.period → ∀ a : I.J₀, I.Rg.Idx (.letter qStrandL) a a → ℂ)
      (φ : Bool → Bool → ∀ a : I.J₀, I.Rg.Idx (.letter qStrandL) a a → ℂ),
      CutQTwists I hμ s φ → CutQBitLaws I hμ s φ →
      ∀ d : CutQSplitData I.toCutRecordCore R G.gauge.toCutGaugeQ I.C (cutOpsB I.toCutPalData) I.hO
        I.toCutPalData.RQl (RQl_rRealB I.toCutPalData) I.RQ (RQ_rRealB I.toCutPalData)
        (rReal_zero_cutPalB I.toCutPalData) I.e,
      Nonempty (CutQTables T R (cutPalB I.toCutPalData) I.Pp (FibreGauge.ofLetters I.Rg G.V G.gauge.unitary) I.C
        (cutOpsB I.toCutPalData) I.hO I.toCutPalData.RQl (RQl_rRealB I.toCutPalData) I.RQ (RQ_rRealB I.toCutPalData)
        (gRZ T R I.Z) (gRZ_rRealB I.toCutPalData T R) (rReal_zero_cutPalB I.toCutPalData) I.e I.tagTr I.lineR d.split)

/-- **The data of type Q exist** when every gauge of type Q at the cut carries split data (`hS`) and the tables of
type Q exist over the splits of split data (`hTb`): the coordinates `cutQCoordsOf` and the split `cutQSplitAt` of the
split data, with the tables over it. -/
theorem cutQDataExists_of_split (hS : CutQSplitDataExist) (hTb : CutQTablesOverSplit) : CutQDataExists := by
  intro q P Lf hdiag scale frt r₀ hr₀ hrh₀ hW₀ _ T I hμ extra R G hE s φ hTw hBL
  obtain ⟨d⟩ := hS T I hμ R G hE s φ hTw hBL
  exact ⟨d.coords, d.split, hTb T I hμ R G hE s φ hTw hBL d⟩

end Data

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
