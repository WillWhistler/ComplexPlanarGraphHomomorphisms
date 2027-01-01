module

public import SymPlGH.Paper.Section14PlusDiscFamilyRowAll
public import SymPlGH.Paper.Section14PlusDiscFamilyRowIndex
public import SymPlGH.Paper.Section14PlusDiscFamilyRowFind

public import SymPlGH.Paper.Section14PlusDiscFamilyEntryConcrete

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


/-- Index in the unpruned family, with the root first and no station copies. -/
def plusFamilyIndex (x : Input D) (pos : List Step) : ℕ :=
  ((plusRunDisc X S x).family.map Prod.snd).idxOf pos

theorem plusFamilyIndex_get {x : Input D} {δ : 𝐃𝐱} {pos : List Step}
    (h : (δ, pos) ∈ (plusRunDisc X S x).family) :
    (plusRunDisc X S x).family[plusFamilyIndex X S x pos]? = some (δ, pos) := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
  have hn := nodup_discPrunedFamily (fun _ => false) (plusRunDisc X S x)
  rw [discPrunedFamily_nopr] at hn
  have ht := hn.idxOf_getElem i (by simpa)
  rw [List.getElem_map, e] at ht
  unfold plusFamilyIndex
  change ((plusRunDisc X S x).family.map Prod.snd).idxOf pos = i at ht
  rw [ht, List.getElem?_eq_getElem hi, e]

theorem plusFamilyIndex_row {x : Input D} {δ : 𝐃𝐱} {pos : List Step} {ω : 𝐎}
    (h : (δ, pos, ω) ∈ plusRunList X S x) :
    (plusRunDisc X S x).family[plusFamilyIndex X S x pos]? = some (δ, pos) :=
  plusFamilyIndex_get X S (mem_family_of_mem_discPruned _ _ _ (mem_plusDiscList.mp h).1)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
/-- All positions in family order. Setting the letter test constantly true retains
the child of every pairing. The extraction program produces the reverse order. -/
theorem plusFamilyPositions_exists :
    ∃ p : Program (Input D) (List (List Step)) (InputBits D) (listBitEncoding stepsBits),
      ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
        p.run x = (plusRunDisc X H.concrete x).family.map Prod.snd := by
  obtain ⟨ep, he⟩ := discEntries_exists X H.concrete H.mapCosts
    (detTreeP 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X) (discLegCOf (Cp := Cp) X) (discLegCP_run X))
    (fun i t w ts c m hc hb hm => detTreeP_run 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X)
      (discLegCOf (Cp := Cp) X) (discLegCP_run X) i t w ts c hc hb m hm)
    (fun _ => true) (constant PB BB true) (fun _ => constant_run _ _ _ _)
    (constant _ _ []) (plusPortBound X) (fun _ _ _ h _ hΔ => discEntryPort_le X H _ h hΔ)
  let pos : Program (DiscEntry 𝐏) (List Step) (discEntryBits _) stepsBits :=
    (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  refine ⟨(reverseFramedList _).comp ((mapFramedList pos).comp ep), ?_⟩
  intro x r root h
  have hl : (readCapLeaf (A := SymPlGH.Paper.Section14Composite.Piece 𝐏) (fun _ : Letter => true = true)) =
      (fun _ => false) := by
    funext d
    cases d <;> simp [readCapLeaf]
  rw [Program.comp_run, Program.comp_run, mapFramedList_run, he x r root h _ (plusRunDisc_at X H h),
    hl, discPrunedFamily_nopr, List.map_map, List.map_reverse, reverseFramedList_run, List.reverse_reverse]
  rfl

/-- A single program accepts the path from any entry of the station list. -/
theorem plusFamilyIndexP_exists :
    ∃ p : Program (Input D × List Step) ℕ (prodBitEncoding (InputBits D) stepsBits) NB,
      ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
        ∀ pos, p.run (x, pos) = plusFamilyIndex X H.concrete x pos := by
  obtain ⟨p, hp⟩ := plusFamilyPositions_exists X H
  refine ⟨(firstIndexFramedList stepsBits).comp
    ((projectSecond _ _).fanout (p.comp (projectFirst _ _))), ?_⟩
  intro x r root h pos
  simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    firstIndexFramedList_run, hp x r root h]
  rfl


end SymPlGH.Paper.Section14Record
