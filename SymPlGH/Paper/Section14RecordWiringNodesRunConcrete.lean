module

public import SymPlGH.Paper.Section14RecordWiringNodesRun
public import SymPlGH.Paper.Section14RecordNodesShadedBigonFinal
public import SymPlGH.Paper.Section14RecordNodesWBConcrete
public import SymPlGH.Paper.Section14RecordNodesShadedLeafFinal
public import SymPlGH.Paper.Section14RecordNodesWLPConcrete

/-!
# Lemma 14.39 (b) along the run of Lemma 14.23, at the matrix of the datum

The five moves write every concatenation and every dual for items consecutive in a round: the contraction
(`concrete_m2Nodes`), the shaded bigon (`concrete_sbNodes`), the unshaded bigon (`concrete_ubNodes`), the shaded doubled
leaf (`concrete_slNodes`) and the unshaded doubled leaf (`concrete_wlpNodes`). So the first record of the run is that
of the entrance, which writes no concatenation and the dual of a leaf only, and any two consecutive records of the run
are joined with every node written for consecutive items (`concrete_records_nodesConsecutive`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} (Cp : FramedCyclicPresentation D period')

/-- **Lemma 14.39 (b) along the run of Lemma 14.23, at the matrix of the datum**: the first record of the run is that
of the entrance, whose program has no concatenation and whose duals are duals of leaves; and any two consecutive
records of the run are joined with every concatenation and every dual written for items consecutive in a round of a
diagram between them. -/
theorem concrete_records_nodesConsecutive {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (x : Input D) :
    (H.concrete.pieces.run x).records.head? = some (H.concrete.pieces.entrance x) ∧
      (H.concrete.pieces.entrance x).EntranceLeafDuals ∧
      List.IsChain (Record.NodesConsecutive (concreteCat X) (recordKit X Cp.tagPeriod))
        (H.concrete.pieces.run x).records :=
  concrete_records_nodesConsecutive_of X Cp H (concrete_sbNodes X Cp W) (concrete_ubNodes X Cp W)
    (concrete_slNodes X Cp W) (concrete_wlpNodes X Cp W) x

end Route

end SymPlGH.Paper.Section14Record
