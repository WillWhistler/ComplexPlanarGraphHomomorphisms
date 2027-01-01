module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageClearRec
public import SymPlGH.Paper.Section14RecordKitCatalogueFormsCovered
public import SymPlGH.Paper.Section14RecordPlusDatumTransportLaws
public import SymPlGH.Paper.Section14RecordAssemblyConcreteMoves

/-!
# The clearing of the unshaded bigon at the matrix of the datum (Theorem 14.10, `Clearing`; Lemma 14.23)

At the matrix of the datum the catalogue has flat concatenations, renamings and new nodes, listed and old words,
transports that keep the colour letters and compose, covered rotations and spelled letters, and the kit has local
detached maps and listed bank letters. So the clearing of the unshaded bigon keeps the invariant of the expansion and
the cover of the faces there (`concrete_wbClearPlusCover`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.CopyPartition SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Decision.Even.Exist
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (rk : ℕ)

/-- **The clearing of the unshaded bigon keeps the invariant of the expansion and the cover of the faces at the
matrix of the datum** (Theorem 14.10, Lemma 14.23). -/
theorem concrete_wbClearPlusCover :
    WBClearPlusCover (concreteCat X) (concreteKt X) (recordKit X rk) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) (concreteFormOps X rk) (Record.wbClearRec (concreteFormOps X rk)) :=
  wbClearPlusCover_rec (concreteFormOps X rk)
    (plusCatalogue_flatCat X (routeBlocks X) (routeBanks X))
    (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
    (plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
    (plusCatalogue_flatNew X (routeBlocks X) (routeBanks X))
    (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
    (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X))
    (concreteCat_rotCovered' X rk) (plusCatalogue_lettersSpelled X)
    (plusCatalogue_trW_nil X (routeBlocks X) (routeBanks X))
    (plusCatalogue_trW_append X (routeBlocks X) (routeBanks X))
    (recordKit_detachedLocal X rk) (recordKit_bank_letters X rk)

end SymPlGH.Paper.Section14Record
