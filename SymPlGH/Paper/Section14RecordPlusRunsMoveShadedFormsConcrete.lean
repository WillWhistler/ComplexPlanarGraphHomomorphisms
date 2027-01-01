module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedFormsOp
public import SymPlGH.Paper.Section14RecordAssemblyConcreteMoves
public import SymPlGH.Paper.Section14RecordPlusDatumFacts
public import SymPlGH.Paper.Section14RecordPlusDatumSpelledNotColour
public import SymPlGH.Paper.Section14RecordPlusDatumTransportLaws

/-!
# The shaded bigon keeps the runs of the stored forms at the matrix of the datum (Lemma 14.9(a), Lemma 14.23)

At the matrix of the datum the operations on forms of the route have rotations with their inverses, the catalogue
keeps the letters apart and spells the listed letters with nonempty words, none of them a colour letter. So the shaded
bigon keeps the runs of the stored forms (`concrete_sbFormsPlus`).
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

/-- **The shaded bigon keeps the runs of the stored forms at the matrix of the datum** (Lemma 14.9(a), Lemma 14.23). -/
theorem concrete_sbFormsPlus (r : ℕ) :
    SbFormsPlus (concreteCat X) (concreteKt X) (recordKit X r) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) (concreteFormOps X r) :=
  sbFormsPlus_of _ _ _ _ _ _ _ (concreteFormOps_rotInv X r)
    (plusCatalogue_lettersApart X (routeBlocks X) (routeBanks X)) (plusCatalogue_route_wl_not_colour X)
    (plusCatalogue_lettersSpelled X) (plusCatalogue_trW_nil X (routeBlocks X) (routeBanks X))
    (plusCatalogue_trW_append X (routeBlocks X) (routeBanks X))

end Route

end SymPlGH.Paper.Section14Record
