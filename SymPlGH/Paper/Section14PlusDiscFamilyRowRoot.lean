module

public import SymPlGH.Paper.Section14PlusDiscFamilyROffEntries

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

/-- The root used for indexing the fold. At a missing outcome use the fixed
empty bend to determine the length of the padding. -/
def plusRunDisc (x : Input D) : 𝐃𝐱 :=
  match (S.pieces.run x).outcome with
  | none => .bend []
  | some (r, root) => (Record.discAt 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐊 r root).getD (.bend [])

/-- Wrap keys for the same root. -/
def plusRunWrapKeys (x : Input D) : List (List Step × WrapKey) :=
  match (S.pieces.run x).outcome with
  | none => []
  | some (r, root) => Record.wrapKeys 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) root 0

/-- The root determines the lift function of an input. -/
def plusRunStepLift (x : Input D) : List Step → Equiv.Perm 𝐕 :=
  match (S.pieces.run x).outcome with
  | none => fun _ => 1
  | some (r, _) => plusRootStepLift X r ((plusRunDisc X S x).term (plusKinds 𝐂 r.program))

/-- Precisely the reached stations at the right offset of a position. -/
def plusRunStations (x : Input D) : 𝐃𝐱 → List Step → List (𝐎) :=
  plusStations 𝐓𝐋𝐔 𝐌 (plusRunStepLift X S x)

/-- The old-name test used for pruning at the root. -/
def plusRunLeaf : 𝐃𝐱 → Bool := readCapLeaf (fun a : Letter => a.1 ∈ 𝐂.oldNames)

/-- The list indexing the disc segment of the fold. -/
def plusRunList (x : Input D) : List (𝐃𝐱 × List Step × (𝐎)) :=
  plusDiscList (plusRunDisc X S x) (plusRunLeaf X) (plusRunStations X S x)

theorem plusRunStations_root (x : Input D) :
    plusRunStations X S x (plusRunDisc X S x) [] = reachedAt 𝐓𝐋𝐔 𝐌 1 :=
  plusStations_root _ _ _ _

theorem plusRunDisc_at {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) :
    Record.discAt 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐊 r root = some (plusRunDisc X H.concrete x) := by
  obtain ⟨hcl, -, -, -, hinv, hplus, hsc, hroot, hlt, -, ht⟩ := H.concrete.pieces.outcome_spec h
  have hmem : r ∈ (recordRun D (concreteEntrance X Cp) selectMove H.concrete.ops x).records := by
    obtain ⟨-, -, h3, -⟩ := H.concrete.pieces.run_spec
    exact (h3 x r root h).2.2.2.2.1
  have hroot' : root < r.exprs.length := hroot ▸ hlt
  have hsc' : r.ScalarsOnce root H.concrete.pieces.scalars := scalarsOnce_of hinv.exprBackward hcl hroot' hsc
  have hf : (([] : List ℕ), ([] : List (List RItem)), root) ∈ r.faces := by rw [hcl.2.2.2]; simp
  have ht' : (nodeValue (recordKit X Cp.tagPeriod) r root).tgt = [] := by rw [← hroot]; exact ht
  obtain ⟨Δ, hΔ, -⟩ := Section14ConcreteParts.compositeLemma_discLeg_bound H H.concrete.pieces.scalars
    x r hmem _ hf ht' hsc'
  change Record.discAt 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐊 r root = some Δ at hΔ
  simp only [plusRunDisc, h, hΔ, Option.getD_some]

end SymPlGH.Paper.Section14Record
