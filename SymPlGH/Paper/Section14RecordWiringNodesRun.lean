module

public import SymPlGH.Paper.Section14RecordWiringNodesContraction
public import SymPlGH.Paper.Section14RecordWiringEntranceLeafDuals
public import SymPlGH.Paper.Section14RecordWiringRunsSeries

/-!
# Lemma 14.39 (b) along the run: every node written for consecutive items

The run of Lemma 14.23 starts at the record of the entrance, which writes no concatenation and the dual of a leaf only
(`Section14Concrete.pieces_entrance_leafDuals`); each move after it writes every concatenation and every dual for
items consecutive in a round (`MoveSpecNodes`), the contraction by `concrete_m2Nodes`. So the first record of the run is
that of the entrance and any two consecutive records of the run are joined with every node written for consecutive
items (`concrete_records_nodesConsecutive_of`, given the shaded bigon, the unshaded bigon and the two doubled leaves).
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

/-- **The five moves at the matrix of the datum write every node for consecutive items** (Lemma 14.39 (b)), the
contraction by `concrete_m2Nodes`, given the other four. -/
theorem concrete_moveSpecNodes_of (W : RouteWireSystem X)
    (hsb : MoveSpecNodes (concreteCat X) (recordKit X Cp.tagPeriod) D (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) .shadedBigon (concreteOp X W Cp.tagPeriod .shadedBigon))
    (hub : MoveSpecNodes (concreteCat X) (recordKit X Cp.tagPeriod) D (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) .unshadedBigon (concreteOp X W Cp.tagPeriod .unshadedBigon))
    (hsl : MoveSpecNodes (concreteCat X) (recordKit X Cp.tagPeriod) D (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) .shadedLeaf (concreteOp X W Cp.tagPeriod .shadedLeaf))
    (hul : MoveSpecNodes (concreteCat X) (recordKit X Cp.tagPeriod) D (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) .unshadedLeaf (concreteOp X W Cp.tagPeriod .unshadedLeaf)) :
    ∀ kind, MoveSpecNodes (concreteCat X) (recordKit X Cp.tagPeriod) D (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) kind (concreteOp X W Cp.tagPeriod kind)
  | .contraction => concrete_m2Nodes W
  | .shadedBigon => hsb
  | .unshadedBigon => hub
  | .shadedLeaf => hsl
  | .unshadedLeaf => hul

/-- **Lemma 14.39 (b) along the run of Lemma 14.23, at the matrix of the datum**: the first record of the run is that
of the entrance, whose program has no concatenation and whose duals are duals of leaves; and any two consecutive
records of the run are joined with every concatenation and every dual written for items consecutive in a round of a
record of the diagram between them. -/
theorem concrete_records_nodesConsecutive_of {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)
    (hsb : MoveSpecNodes (concreteCat X) (recordKit X Cp.tagPeriod) D (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) .shadedBigon (concreteOp X W Cp.tagPeriod .shadedBigon))
    (hub : MoveSpecNodes (concreteCat X) (recordKit X Cp.tagPeriod) D (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) .unshadedBigon (concreteOp X W Cp.tagPeriod .unshadedBigon))
    (hsl : MoveSpecNodes (concreteCat X) (recordKit X Cp.tagPeriod) D (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) .shadedLeaf (concreteOp X W Cp.tagPeriod .shadedLeaf))
    (hul : MoveSpecNodes (concreteCat X) (recordKit X Cp.tagPeriod) D (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) .unshadedLeaf (concreteOp X W Cp.tagPeriod .unshadedLeaf))
    (x : Input D) :
    (H.concrete.pieces.run x).records.head? = some (H.concrete.pieces.entrance x) ∧
      (H.concrete.pieces.entrance x).EntranceLeafDuals ∧
      List.IsChain (Record.NodesConsecutive (concreteCat X) (recordKit X Cp.tagPeriod))
        (H.concrete.pieces.run x).records :=
  ⟨rfl, H.concrete.pieces_entrance_leafDuals x,
    H.concrete.records_nodes (concrete_moveSpecNodes_of X Cp W hsb hub hsl hul) x⟩

end Route

end SymPlGH.Paper.Section14Record
