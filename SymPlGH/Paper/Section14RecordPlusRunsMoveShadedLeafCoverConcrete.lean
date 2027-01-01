module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoverOp
public import SymPlGH.Paper.Section14RecordAssemblyConcreteMoves
public import SymPlGH.Paper.Section14RecordShadedLeafRouteTestBoxes
public import SymPlGH.Paper.Section14RecordKitClosed
public import SymPlGH.Paper.Section14RecordPlusDatumWords

/-!
# The shaded doubled leaf keeps the cover of the faces at the matrix of the datum (Lemma 14.23)

At the matrix of the datum the kit keeps its open laws, closed trees are plane, the boxes of the route test are
base-vector forms of the kit, and the catalogue of the expansion renames flatly and lists its old words; so the cover
of the faces goes over to the record after the shaded doubled leaf, given that the move is a move of the run
(`concrete_slCover`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {r : ℕ}

/-- **The shaded doubled leaf keeps the cover of the faces** at the matrix of the datum (Lemma 14.23), for the move
of the run. -/
theorem concrete_slCover (W : RouteWireSystem X)
    (hM : MoveSpec D (recordKit X r) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X)
      .shadedLeaf (shadedLeafOp (concreteFormOps X r) (routeTest W) dispScalar)) :
    SLCoverPlus D (concreteCat X) (recordKit X r) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) (concreteFormOps X r) (routeTest W) dispScalar :=
  slCoverPlus_of D (concreteFormOps X r) (routeTest W) dispScalar hM (kitLaws W (routeBlocks X))
    (closedPlane (routeBlocks X)) (concrete_slBoxForm W r (routeBlocks X).letters)
    (plusCatalogue_flatRename X (routeBlocks X) (routeBanks X)) (plusCatalogue_flatNew X (routeBlocks X) (routeBanks X))
    (recordKit_detachedLocal X r) (plusCatalogue_flatCat X (routeBlocks X) (routeBanks X))
    (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X)) (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X))

end Route

end SymPlGH.Paper.Section14Record
