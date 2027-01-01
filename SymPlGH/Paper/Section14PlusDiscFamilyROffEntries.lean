module

public import SymPlGH.Paper.Section14PlusDiscFamilyROffConcrete

/-! The stations of the pruned disc family on the closed record of the run (Lemma 14.36). -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB windowsProgram windowsProgram_run)
open SymPlGH.Record.Direct.CoreProg (wordLens wordLensProgram wordLensProgram_run)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝐂𝐏" => concreteCataloguePrograms X
local notation "𝐊𝐏" => datumKitPrograms X Cp.tagPeriod



open SymPlGH.Paper.StepsDiscs

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐞𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐞𝐱)
local notation "𝐌" => plusML X 𝐑 𝐞𝐱
local notation "𝐕" => ClassVariant D DL DR C
variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 640000 in
/-- **The list of the discs at their reached stations, from the innermost outwards**
(Lemma 14.36). Each retained position contributes its entries at precisely the
reached blocks of its right offset. -/
theorem discStationEntries_exists :
    ∃ p : Program (Input D) (List (DiscEntry (plusDataAt X 𝐑 𝐞𝐱) × (Equiv.Perm 𝐕 × Fin (𝐌).blocks)))
        (InputBits D) (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))),
      ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
        ∀ Δ, Record.discAt 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐊 r root = some Δ →
          p.run x =
            (plusDiscList Δ (readCapLeaf (fun a : Letter => a.1 ∈ 𝐂.oldNames))
              (plusStations 𝐓𝐋𝐔 𝐌 (plusRootStepLift X r (Δ.term (plusKinds 𝐂 r.program))))).map
              fun k => (discEntryOf (Record.wrapKeys 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) root 0) (k.1, k.2.1), k.2.2) := by
  obtain ⟨ep, he⟩ := discEntriesC_exists X H
  obtain ⟨op, ho⟩ := discROff_exists X H
  refine ⟨rOffStationsP ep op (reachedAt 𝐓𝐋𝐔 𝐌), ?_⟩
  intro x r root h Δ hΔ
  rw [rOffStationsP_run ep op (reachedAt 𝐓𝐋𝐔 𝐌) x _ _ _ (he x r root h Δ hΔ) (ho x r root h Δ hΔ)]
  simp only [plusDiscList, plusStations, List.map_flatMap, List.map_map, Function.comp_def]

end SymPlGH.Paper.Section14Record
