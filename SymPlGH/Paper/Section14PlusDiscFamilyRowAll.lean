module

public import SymPlGH.Paper.Section14PlusDiscFamilyRowRoot
public import SymPlGH.Paper.Section14PlusTableRead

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

variable (S : Section14Concrete X Cp)

local notation "𝐏" => plusDataAt X 𝐑 𝐞𝐱
local notation "𝐃𝐱" => Disc Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)
local notation "𝐎" => Equiv.Perm 𝐕 × Fin (𝐌).blocks

open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)

local notation "𝐬₀" => reachedAt 𝐓𝐋𝐔 𝐌 1

/-- The row of the station list before choosing shapes and earlier rows. -/
def plusRunEntry (x : Input D) (k : 𝐃𝐱 × List Step × (𝐎)) : DiscEntry 𝐏 × (𝐎) :=
  (discEntryOf (plusRunWrapKeys X S x) (k.1, k.2.1), k.2.2)

/-- A missing outcome contributes the fixed stations at the empty bend. -/
theorem plusRunList_none {x : Input D} (h : (S.pieces.run x).outcome = none) :
    plusRunList X S x = (𝐬₀).map (fun ω => (.bend [], [], ω)) := by
  simp [plusRunList, plusDiscList, plusRunDisc, h, discPrunedFamily, plusRunStations, plusStations]

theorem plusRunStations_base :
    ((1 : Equiv.Perm 𝐕), (𝐌).readingBlock) ∈ 𝐬₀ :=
  (mem_reachedAt 𝐓𝐋𝐔 𝐌).mpr ⟨rfl, (𝐓𝐋𝐔).reached_readingBlock 𝐌⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- **The uniform list of entries**, including inputs without an outcome.
The list has exactly one entry per position and station on every input. -/
theorem plusRunEntries_exists :
    ∃ p : Program (Input D) (List (DiscEntry 𝐏 × (𝐎))) (InputBits D)
      (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))),
      ∀ x, p.run x = (plusRunList X H.concrete x).map (plusRunEntry X H.concrete x) := by
  obtain ⟨ep, he⟩ := discStationEntries_exists X H
  let fallback : List (DiscEntry 𝐏 × (𝐎)) := (𝐬₀).map fun ω => (discEntryOf [] (.bend [], []), ω)
  refine ⟨ifProgram (plusHasTextP X H.concrete) ep (constant _ _ fallback), ?_⟩
  intro x
  rw [ifProgram_run, plusHasTextP_run, plusFoldText_isSome]
  rcases h : (H.concrete.pieces.run x).outcome with _ | ⟨r, root⟩
  · rw [plusRunList_none X H.concrete h]
    simp [fallback, plusRunEntry, plusRunWrapKeys, h, constant_run, Function.comp_def]
  · have hΔ := plusRunDisc_at X H h
    unfold plusRunEntry
    simp only [Option.isSome_some, ↓reduceIte, he x r root h _ hΔ, plusRunList, plusRunLeaf,
      plusRunStations, plusRunStepLift, plusRunWrapKeys, h]

end SymPlGH.Paper.Section14Record
