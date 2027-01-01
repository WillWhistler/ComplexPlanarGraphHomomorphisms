module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVisit
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedFormsConcrete
public import SymPlGH.Paper.Section14RecordKitCatalogueFormsCovered
public import SymPlGH.Paper.Section14RecordPlusDatumWords

/-!
# The host visit keeps the invariant of the expansion and the cover of the faces at the matrix of the datum (Theorem 14.10, Lemma 14.23)

At the matrix of the datum the operations on forms of the route rotate inverses, the catalogue covers the rotations,
carries its currents past words letter by letter, lists and spells the words of every program and spells the listed
letters. So the host visit on records keeps the invariant of the expansion and the cover of the faces
(`concrete_wbVisitPlusCover`).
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

/-- **The host visit keeps the invariant of the expansion and the cover of the faces at the matrix of the datum**
(Theorem 14.10, Lemma 14.23). -/
theorem concrete_wbVisitPlusCover (r : ℕ) :
    WBVisitPlusCover (concreteCat X) (concreteKt X) (recordKit X r) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) (routeBanks X).vac (fun s => s.strip.clean₃ (concreteKt X))
      (Record.visitRec (concreteFormOps X r)) :=
  wbVisitPlusCover_visitRec (concreteFormOps X r) (concreteFormOps_rotInv X r) (concreteCat_rotCovered' X r)
    (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
    (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
    (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X)) (plusCatalogue_lettersSpelled X)
    (plusCatalogue_trW_nil X (routeBlocks X) (routeBanks X)) (plusCatalogue_trW_append X (routeBlocks X) (routeBanks X))

end Route

end SymPlGH.Paper.Section14Record
