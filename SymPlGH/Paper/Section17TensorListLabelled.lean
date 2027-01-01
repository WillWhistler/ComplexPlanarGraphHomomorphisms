module

public import SymPlGH.Paper.Section17TensorListAt
public import SymPlGH.Paper.Section17ReaderAdjPadded
public import SymPlGH.Paper.Section17AnyPeriod

/-! # One number field with a complete Hermitian family of labels at every position -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section17

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary.TypedRecord
open SymPlGH.Evaluation.Ordinary.TypedRecord.Strand SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
open SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary SymPlGH.Geometry SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Record
open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open Matrix
open scoped Matrix Kronecker BigOperators

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fGy CutRecordCore.dGy
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.aG
attribute [local instance] CutRecordCore.fBlk CutRecordCore.dBlk CutRecordCore.nB CutRecordCore.nD
variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
attribute [local instance] CutQCoords.grp CutQCoords.deq CutQCoords.nz CutQTables.nzR CutQTables.nzT

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T)
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
  (V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ)

/-- All the assertions on the tensors of the list, with the controlled labels
on their read ranges and the default label on the complement. -/
def LabelledTensorList : Prop :=
  ∃ (extra : Finset ℂ) (R : PhysRecordField P (physCover T extra))
    (V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ)
    (hU : ∀ y l m, (V y l m)ᴴ * V y l m = 1 ∧ V y l m * (V y l m)ᴴ = 1),
    CutTensorField T I R V ∧ CutArrayLaws T I R ∧
      (∀ t₀, ListTablesAtCut T I R (FibreGauge.ofLetters I.Rg V hU) t₀ ∧
        CutPaddedTags T I R (FibreGauge.ofLetters I.Rg V hU) t₀) ∧
      (MatrixListAtField T I R V ∨ CliffordListAtField T I R V)

/-- With the adjoint law at the cut, use precisely the gauge and record field of the list. -/
theorem labelledTensorList_of_cut (hadj : CutReaderAdj I.toCutRecordCore) :
    LabelledTensorList T I := by
  obtain ⟨extra, R, V, hU, hE, hL, hT, hB⟩ := tensorList_at_cut T I
  exact ⟨extra, R, V, hU, hE, hL, fun t₀ =>
    ⟨hT t₀, cutPaddedTags T I R _ t₀ hadj (hT t₀)⟩, hB⟩

/-- **Lemma 17.29**, with the actual operators on the labels, including the odd readers. -/
theorem lemma_17_29_labelled_at_inputs {q : ℕ} (P : Presentation q)
    (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
    (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
    (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
    {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0) [NeZero Lf.period]
    (hord : 2 ≤ Lf.order) :
    ∃ T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀, ∃ I : CutRecordInputs T,
      cutRecordCoreWeightsAll I.toCutRecordCore ∧ LabelledTensorList T I := by
  obtain ⟨T, I, h⟩ := cutInputsEveryAll_readsAll P Lf hdiag scale frt hr₀ hrh₀ hW₀ hord
  exact ⟨T, I, h.1, labelledTensorList_of_cut T I h.2⟩

open SymPlGH.Paper.Section17AnyPeriod in
/-- **Lemma 17.29 at a period of the choice.** Move the reference through the common period.
Its moments are unchanged. At each position the operators chosen in the same number field
as the tensors form a Hermitian resolution of the identity. -/
theorem lemma_17_29_labelled_at_period {q : ℕ} (P : Presentation q)
    (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
    (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
    (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
    {ℓ : ℕ} (hℓ : Lf.toPeriodicLift.IsPeriod ℓ)
    {r₀ : ℕ} (hr₀ : Odd r₀) (_hrh₀ : r₀ < ℓ) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)
    (hord : 2 ≤ Lf.order) :
    letI : NeZero Lf.period := NeZero.of_pos Lf.toPeriodicLift.period_pos
    (∀ a, liftMoment Lf a (r₀ % gcdPeriod Lf ℓ) = liftMoment Lf a r₀) ∧
    ∃ T : PhysTagsC Lf hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀)
      (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀), ∃ I : CutRecordInputs T,
        cutRecordCoreWeightsAll I.toCutRecordCore ∧ LabelledTensorList T I := by
  let _ : NeZero Lf.period := NeZero.of_pos Lf.toPeriodicLift.period_pos
  exact ⟨fun a => liftMoment_mod_gcdPeriod hℓ a r₀,
    lemma_17_29_labelled_at_inputs P Lf hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀)
      (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀) hord⟩

end SymPlGH.Paper.Section17
