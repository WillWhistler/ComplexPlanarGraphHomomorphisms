module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceChainsEnd
public import SymPlGH.Paper.Section14RecordAssemblyConcreteEntranceCovered
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormFlat
public import SymPlGH.Paper.Section14RecordPlusRunsFlatReach

/-!
# The ribbons of the entrance at the matrix of the datum as chains (Lemma 14.40, (R3); Lemma 14.21)

At the matrix of the datum the entrance is covered by the catalogue (`concreteEntrance_covered`), whose program of
the expansion keeps the occurrences of the flattened nodes (`plusCatalogue_flatCat`, `plusCatalogue_flatReach`); so
any two occurrences of a node of its program that is not a shared leaf are joined by a chain of steps of its diagram
(`concreteEntrance_chains`), the hypothesis `hch` of `concreteEntrance_plusInv`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record SymPlGH.Source

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

variable (x : Input D) {period' : ℕ} (Cp : FramedCyclicPresentation D period')

/-- **The ribbons of the entrance at the matrix of the datum as chains on its diagram** (Lemma 14.21). -/
theorem concreteEntrance_chains :
    Record.WRibbonsChain (concreteCat X) (recordKit X Cp.tagPeriod) (concreteEntrance X Cp x) :=
  entrance_chains _ x _ (routeFormOps X Cp.tagPeriod) (concreteBoxes X Cp.tagPeriod) _
    (plusCatalogue_flatCat X (routeBlocks X) (routeBanks X)) (plusCatalogue_flatReach X (routeBlocks X) (routeBanks X))
    (routeEntranceFaceKit X x Cp).classWires (concreteEntrance_covered X x Cp)

end Route

end SymPlGH.Paper.Section14Record
