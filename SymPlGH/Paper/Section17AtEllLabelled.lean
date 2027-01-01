module

public import SymPlGH.Paper.Section17ChosenPeriod
public import SymPlGH.Paper.Section17TensorListLabelled

/-! The labelled tensor list on the original reference at any chosen period. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section17AtEll

open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Assembly SymPlGH.Paper.Section17 SymPlGH.Evaluation.Parity
open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Evaluation.Ordinary.TypedRecord.Strand SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
open SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record

/-- **Lemma 17.29(a)** at the prescribed full period. The tags, weights and
all labelled operators use the reference itself in the same records. -/
theorem lemma_17_29_at_period {q : ℕ} (P : Presentation q)
    (Lf : OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
    (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
    (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
    {ℓ : ℕ} (hℓ : Lf.toPeriodicLift.IsPeriod ℓ) {r₀ : ℕ} (hr₀ : Odd r₀)
    (hrh₀ : r₀ < ℓ) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0) (hord : 2 ≤ Lf.order) :
    let A := Lf.atFullPeriod hℓ
    letI : NeZero A.period := NeZero.of_pos A.toPeriodicLift.period_pos
    let hlt : r₀ < A.period := (Lf.atFullPeriod_period hℓ).symm ▸ hrh₀
    ∃ T : PhysTagsC A hdiag scale frt hr₀ hlt hW₀, ∃ I : CutRecordInputs T,
      cutRecordCoreWeightsAll I.toCutRecordCore ∧ LabelledTensorList T I := by
  let A := Lf.atFullPeriod hℓ
  let _ : NeZero A.period := NeZero.of_pos A.toPeriodicLift.period_pos
  have hlt : r₀ < A.period := (Lf.atFullPeriod_period hℓ).symm ▸ hrh₀
  exact lemma_17_29_labelled_at_inputs P A hdiag scale frt hr₀ hlt hW₀ hord

end SymPlGH.Paper.Section17AtEll
