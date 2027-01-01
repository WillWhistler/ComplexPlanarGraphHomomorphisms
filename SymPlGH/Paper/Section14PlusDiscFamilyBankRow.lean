module

public import SymPlGH.Paper.Section14PlusDiscFamilyRowAll
public import SymPlGH.Paper.Section14PlusDiscFamilyRowIndex
public import SymPlGH.Paper.Section14PlusDiscFamilyRowFind

public import SymPlGH.Paper.Section14PlusDiscFamilyBankIndex

/-! From station rows to the indices used by the local tensor programs (Lemma 14.36). -/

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


open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

set_option backward.isDefEq.respectTransparency false in
/-- Query the unpruned family at a row of the station list. Several rows can
refer to the same disc. A missing outcome imposes no condition on the query. -/
theorem plusFamilyRowP_exists :
    ∃ p : Program (Input D × ℕ) ℕ (prodBitEncoding (InputBits D) NB) NB,
      ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
        ∀ t (ht : t < (plusRunList X H.concrete x).length),
        (plusRunDisc X H.concrete x).family[p.run (x, t)]? =
          some ((plusRunList X H.concrete x)[t].1, (plusRunList X H.concrete x)[t].2.1) := by
  obtain ⟨idx, hi⟩ := plusFamilyIndexP_exists X H
  obtain ⟨ep, he⟩ := plusRunEntries_exists X H
  let fst := projectFirst (InputBits D) NB
  let pos : Program (DiscEntry 𝐏 × (𝐎)) (List Step) (prodBitEncoding (discEntryBits _) (finTypeBits _)) stepsBits :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (projectFirst _ _)))
  refine ⟨idx.comp (fst.fanout (getDP (projectSecond _ _) (((mapFramedList pos).comp ep).comp fst) [])), ?_⟩
  intro x r root h t ht
  simp only [Program.comp_run, Program.fanout_run, fst, projectFirst_run, projectSecond_run,
    getDP_run, mapFramedList_run, he, hi x r root h, List.map_map]
  rw [List.getD_eq_getElem _ _ (by simpa), List.getElem_map]
  exact plusFamilyIndex_row X H.concrete (List.getElem_mem ht)


end SymPlGH.Paper.Section14Record
