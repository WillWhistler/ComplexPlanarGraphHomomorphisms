module

public import SymPlGH.Paper.Section14RecordPlusRunsEntrancePlusInv
public import SymPlGH.Paper.Section14RecordAssemblyConcreteEntranceCovered
public import SymPlGH.Paper.Section14RecordPlusRunsFlatReach
public import SymPlGH.Paper.Section14RecordPlusDatumFacts
public import SymPlGH.Paper.Section14RecordPlusDatumWords
public import SymPlGH.Paper.Section14RecordPlusFlatWordPos
public import SymPlGH.Paper.Section14RecordPlusDatumSpelledNotColour
public import SymPlGH.Paper.Section14RecordPlusDatumTransportLaws
public import SymPlGH.Paper.Section14RecordPlusRunsFormRotateAt
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceChainsConcrete

/-!
# The runs of the stored forms of the entrance at the matrix of the datum (Lemma 14.21, Lemma 14.23)

At the matrix of the datum the nodes of the entrance have their expansions (its words are listed and old, it is well
typed and covered), its strings are spelled by nonempty words, and no spelled letter is a colour letter. Its rotations
carry the runs (`concreteEntrance_rotRunsAt`), so the stored forms of the entrance carry their runs
(`concreteEntrance_formsRun`); with the chains of its occurrences, the invariant of the expansion holds at the
entrance (`concreteEntrance_plusInv`).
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

/-- **The nodes of the entrance at the matrix of the datum have their expansions.** -/
theorem concreteEntrance_expOK (W : RouteWireSystem X) :
    Record.ExpOK (concreteCat X) (recordKit X Cp.tagPeriod) (concreteEntrance X Cp x) :=
  ⟨plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) _,
    plusCatalogue_oldWords X (routeBlocks X) (routeBanks X) _,
    entranceWithForms_typed (routeEntranceFormsKit X x Cp W) (fun _ h => h), concreteEntrance_covered X x Cp⟩

/-- **The strings of the nodes of the entrance at the matrix of the datum are not empty.** -/
theorem concreteEntrance_pos : ∀ q < (concreteEntrance X Cp x).program.length,
    ¬ Record.SharedLeaf (recordKit X Cp.tagPeriod) (concreteEntrance X Cp x) q →
    0 < (((concreteCat X).plusProgram (concreteEntrance X Cp x).program).word
      ((concreteCat X).flatAddr (concreteEntrance X Cp x).program q)).length := by
  have hne : ∀ p < (concreteEntrance X Cp x).program.length, (concreteEntrance X Cp x).program.word p ≠ [] := by
    intro p hp h
    have := length_word_of_leaves _ (entranceWithForms_programOfLeaves _ _ _ _ _ _ _) p hp
    unfold concreteEntrance at h
    rw [h] at this
    simp at this
  exact fun q hq _ => Record.flatWord_pos (plusCatalogue_lettersSpelled X) (concreteEntrance_onWord X x Cp) hne q hq

/-- **The entrance at the matrix of the datum carries the runs through its rotations.** -/
theorem concreteEntrance_rotRunsAt (W : RouteWireSystem X) :
    Record.RotRunsAt (concreteCat X) (recordKit X Cp.tagPeriod) (concreteEntrance X Cp x) :=
  Record.rotRunsAt_holds ⟨concreteEntrance_expOK X x Cp W, concreteEntrance_pos X x Cp⟩
    (plusCatalogue_transColour X (routeBlocks X) (routeBanks X)) (concreteEntrance_rotSides X Cp x)
    (plusCatalogue_trW_nil X (routeBlocks X) (routeBanks X)) (plusCatalogue_trW_append X (routeBlocks X) (routeBanks X))

/-- **The stored forms of the entrance at the matrix of the datum carry their runs** (the clause `forms` of the
invariant of the expansion at the entrance). -/
theorem concreteEntrance_formsRun (W : RouteWireSystem X) :
    Record.FormsRun (concreteCat X) (recordKit X Cp.tagPeriod) (concreteEntrance X Cp x) := by
  refine entranceWithForms_formsRun _ x _ (routeFormOps X Cp.tagPeriod) (concreteBoxes X Cp.tagPeriod) _
    (routeEntranceFaceKit X x Cp).classWires (concreteEntrance_covered X x Cp)
    (plusCatalogue_flatCat X (routeBlocks X) (routeBanks X)) (plusCatalogue_flatReach X (routeBlocks X) (routeBanks X))
    (concreteEntrance_expOK X x Cp W) (concreteEntrance_rotRunsAt X x Cp W)
    (plusCatalogue_lettersApart X (routeBlocks X) (routeBanks X))
    (plusCatalogue_transColour X (routeBlocks X) (routeBanks X)) (concreteEntrance_pos X x Cp) ?_
  intro _ _ _ _ a ha
  unfold PlusCatalogue.flatW at ha
  obtain ⟨b, -, hb⟩ := List.mem_flatMap.1 ha
  exact plusCatalogue_route_wl_not_colour X b a hb

/-- **The invariant of the expansion at the entrance at the matrix of the datum** (Lemma 14.21, Lemma 14.23). -/
theorem concreteEntrance_plusInv (W : RouteWireSystem X) :
    PlusInv (concreteCat X) (recordKit X Cp.tagPeriod) (concreteEntrance X Cp x) :=
  entranceWithForms_plusInv _ x _ (routeFormOps X Cp.tagPeriod) (concreteBoxes X Cp.tagPeriod) _
    (routeEntranceFaceKit X x Cp).classWires (concreteEntrance_covered X x Cp)
    (plusCatalogue_flatCat X (routeBlocks X) (routeBanks X)) (plusCatalogue_flatReach X (routeBlocks X) (routeBanks X))
    (concreteEntrance_chains X x Cp) (concreteEntrance_formsRun X x Cp W)

end Route

end SymPlGH.Paper.Section14Record
