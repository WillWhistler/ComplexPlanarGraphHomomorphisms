module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafFormsOp
public import SymPlGH.Paper.Section14RecordShadedLeafRouteTestBoxes
public import SymPlGH.Paper.Section14RecordKitCatalogueFormsCovered
public import SymPlGH.Paper.Section14RecordMoveShadedLeafWordsFacts
public import SymPlGH.Paper.Section14RecordPlusDatumFacts
public import SymPlGH.Paper.Section14RecordPlusDatumWords
public import SymPlGH.Paper.Section14RecordPlusDatumSpelledNotColour
public import SymPlGH.Paper.Section14RecordPlusDatumTransportLaws

/-!
# The shaded doubled leaf keeps the runs of the stored forms at the matrix of the datum (Lemma 14.22, Lemma 14.23)

At the matrix of the datum the facts of the catalogue, of the kit and of the operations on forms that the runs of the
stored forms after the shaded doubled leaf need (`slFormsPlus_of`) hold: the transports carry no colour, the letters
are apart, listed, old and spelled, the wires of the banks carry no colour letter, and the catalogue covers the
rotations, the forms and the boxes; the box test of the route gives base-vector boxes. So the shaded doubled leaf
keeps the runs of the stored forms (`concrete_slFormsPlus`), when it is a move of the run and the rotation maps after
it carry the runs of the forms.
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

/-- **No letter of the wires of the banks is a colour letter** at the matrix of the datum. -/
theorem concrete_bankWires_not_colour (r : ℕ) (ws : List ℕ)
    (_ : ∀ b ∈ ws, ∃ s, (recordKit X r).bank s ((recordKit X r).wire b)) :
    ∀ a ∈ (concreteCat X).flatW (ws.map (recordKit X r).wire), (concreteCat X).isColour a = false := by
  intro a ha
  unfold PlusCatalogue.flatW at ha
  obtain ⟨y, -, hy⟩ := List.mem_flatMap.mp ha
  exact plusCatalogue_route_wl_not_colour X y a hy

/-- **The shaded doubled leaf keeps the runs of the stored forms at the matrix of the datum** (Lemma 14.22, proof of
Lemma 14.23), when it is a move of the run. -/
theorem concrete_slFormsPlus (W : RouteWireSystem X) (r : ℕ)
    (hMS : MoveSpec D (recordKit X r) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X)
      .shadedLeaf (shadedLeafOp (concreteFormOps X r) (routeTest W) dispScalar)) :
    SLFormsPlus D (concreteCat X) (recordKit X r) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) (concreteFormOps X r) (routeTest W) dispScalar :=
  slFormsPlus_of D (concretePM X) (concreteFormOps X r) (routeTest W) dispScalar (kitLaws W (routeBlocks X))
    (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
    (plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
    (plusCatalogue_flatNew X (routeBlocks X) (routeBanks X)) (recordKit_detachedLocal X r)
    (plusCatalogue_lettersApart X (routeBlocks X) (routeBanks X)) (concrete_bankWires_not_colour r)
    (concreteCat_rotCovered' X r) (concreteCat_formsCovered X r) (recordKit_bank_letters X r)
    (concreteCat_boxCovered X r) (concrete_slBoxForm W r (routeBlocks X).letters)
    (fun _ d hI => (Record.sl_cfineString hI d).1)
    (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
    (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X)) (plusCatalogue_lettersSpelled X) hMS
    (concreteFormOps_rotInv X r) (plusCatalogue_trW_nil X (routeBlocks X) (routeBanks X))
    (plusCatalogue_trW_append X (routeBlocks X) (routeBanks X))

end Route

end SymPlGH.Paper.Section14Record
