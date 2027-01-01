module

public import SymPlGH.Assembly.CutInputsEvery
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSuperPins
public import SymPlGH.Paper.Section17LoopWeightsSharedAtOf
public import SymPlGH.Paper.Section17LoopWeightsMatrixDatum
public import SymPlGH.Paper.Section17LoopWeightsQueerDatum
public import SymPlGH.Paper.Section17LoopWeightsSuperTypes
public import SymPlGH.Paper.Section17LoopWeightsInputsAtDatum
public import SymPlGH.Paper.Section17LoopWeightsBranchesOf
public import SymPlGH.Paper.Section17LoopWeightsBranchesAt

/-!
# The record tags with the inputs at the cut at every presentation, with the weights of the loop at every label

Lemma 17.24. At every presentation of the normal form of order at least two the record tags carry inputs at the cut
whose cup weights average every function of `y` at every label (`cutInputsEveryAll_weightsAll`): in the plain case by
the producers at the neutral cut, and outside it at the braided cut fermion, where the weights of the record cup
average at every pair.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section17

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Evaluation.Parity
open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

/-- **The record tags with the inputs at the cut at every presentation, with the weights of the loop at every
label and self-adjoint readers.** -/
theorem cutInputsEveryAll_readsAll {q : ℕ} (P : Presentation q)
    (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
    (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
    (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
    {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0) [NeZero Lf.period]
    (hord : 2 ≤ Lf.order) :
    ∃ T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀, ∃ I : CutRecordInputs T,
      cutRecordReadsAll I.toCutRecordCore := by
  refine cutInputs_of_branchesW (fun {_} P Lf hdiag scale frt {_} hr₀ hrh₀ hW₀ _ hord => ?_)
    P Lf hdiag scale frt hr₀ hrh₀ hW₀ hord
  have hpin := cutFermionSuperPinsAt_of Lf hdiag scale frt hr₀ hrh₀ hW₀
    (cutSectorVacPinAt Lf hdiag scale frt hr₀ hrh₀ hW₀)
  have hs := cutFermionSharedAtW_of Lf hdiag scale frt hr₀ hrh₀ hW₀ hpin
  exact cutBranchesAtW_of_fermion Lf hdiag scale frt hr₀ hrh₀ hW₀
    (cutFermionBraidedAt Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (cutFermionInputsAtW_of_superPoints Lf hdiag scale frt hr₀ hrh₀ hW₀
      (cutFermionCupStandardAt Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (cutFermionSuperInputsAtW_of_types Lf hdiag scale frt hr₀ hrh₀ hW₀ hpin
        (cutFermionMatrixInputsAtW_of Lf hdiag scale frt hr₀ hrh₀ hW₀ hpin hs)
        (cutFermionQueerInputsAtW_of Lf hdiag scale frt hr₀ hrh₀ hW₀ hpin hs)))

/-- **The record tags with the inputs at the cut at every presentation, with the weights of the loop at every
label.** -/
theorem cutInputsEveryAll_weightsAll {q : ℕ} (P : Presentation q)
    (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
    (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
    (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
    {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0) [NeZero Lf.period]
    (hord : 2 ≤ Lf.order) :
    ∃ T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀, ∃ I : CutRecordInputs T,
      cutRecordCoreWeightsAll I.toCutRecordCore := by
  obtain ⟨T, I, h⟩ := cutInputsEveryAll_readsAll P Lf hdiag scale frt hr₀ hrh₀ hW₀ hord
  exact ⟨T, I, h.1⟩

end SymPlGH.Paper.Section17
