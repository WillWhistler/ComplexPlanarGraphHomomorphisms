module

public import SymPlGH.Paper.Section14PlusWrapCrossLetterMap
public import SymPlGH.Paper.Section14PlusKeyGateRCSplit
public import SymPlGH.Paper.Section14PlusKeyGateRKSplit
public import SymPlGH.Paper.Section14PlusKeyGateFact

/-! # The two crossing tables split and the full crossing passes a word -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record


open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite SymPlGH.Core SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.StepsDiscs.GateValue

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]


/-- The table splits at the outer letter for a cup and at the middle pair for a cap. -/
theorem plusCrossReadSplit : PlusCrossReadSplit X :=
  ⟨plusCrossRCW_cons X, plusCrossRKW_cons X⟩

/-- F2 for all four port shapes, with no remaining hypotheses on the table. -/
theorem plusCrossPasses_all : PlusCrossPasses X :=
  plusCrossPasses X (plusCrossReadSplit X)


end SymPlGH.Paper.Section14Record
