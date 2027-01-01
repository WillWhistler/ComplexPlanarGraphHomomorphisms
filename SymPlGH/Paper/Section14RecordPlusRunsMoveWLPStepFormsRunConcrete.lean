module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPStepFormsRun
public import SymPlGH.Paper.Section14RecordAssemblyConcrete
public import SymPlGH.Paper.Section14RecordAssemblyConcreteMoves
public import SymPlGH.Paper.Section14RecordPlusDatumWords
public import SymPlGH.Paper.Section14RecordPlusDatumFacts
public import SymPlGH.Paper.Section14RecordPlusDatumSpelledNotColour
public import SymPlGH.Paper.Section14RecordPlusDatumTransportLaws

/-!
# The move for one term at an unshaded doubled leaf keeps the runs of the stored forms at the matrix of the datum
(Lemma 14.11, Lemma 14.23)

At the matrix of the datum the transports carry no colour, the letters are apart, listed, old and spelled, the wires
carry no colour letter, the inverse transports are those of the rotations and the transports compose; so the move for
one term with the emission of the kit keeps the runs of the stored forms (`concrete_wlpStepForms`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.CopyPartition SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Decision.Even.Exist
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (rk : ℕ)

/-- **The move for one term at an unshaded doubled leaf keeps the runs of the stored forms at the matrix of the
datum** (Lemma 14.11 with Lemma 14.23). -/
theorem concrete_wlpStepForms :
    WLPStepForms (concreteCat X) (recordKit X rk) (concreteKt X) (routeBlocks X).letters (concreteFormOps X rk)
      (leafEmission (concreteFormOps X rk) vacScalar routeDecoder) :=
  wlpStepForms_of (concreteFormOps X rk) vacScalar routeDecoder
    (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
    (plusCatalogue_flatRename X (routeBlocks X) (routeBanks X))
    (plusCatalogue_flatNew X (routeBlocks X) (routeBanks X)) (recordKit_detachedLocal X rk)
    (plusCatalogue_lettersApart X (routeBlocks X) (routeBanks X))
    (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
    (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X)) (plusCatalogue_lettersSpelled X)
    (plusCatalogue_route_wl_not_colour X) (concreteFormOps_rotInv X rk)
    (plusCatalogue_trW_nil X (routeBlocks X) (routeBanks X))
    (plusCatalogue_trW_append X (routeBlocks X) (routeBanks X))

end Route

end SymPlGH.Paper.Section14Record
