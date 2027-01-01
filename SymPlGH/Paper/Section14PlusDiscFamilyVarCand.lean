module
public import SymPlGH.Paper.Section14PlusDiscFamilyVarRoot
public import SymPlGH.Paper.Section14PlusDiscFamilyCandEntry

/-! The local variables as a program on the entry inputs of C1. -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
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
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐞𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐞𝐱)
local notation "𝐌" => plusML X 𝐑 𝐞𝐱
local notation "𝐕" => ClassVariant D DL DR C

variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

local notation "𝐀" => Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱)
local notation "𝐗" => plusX X 𝐑 𝐞𝐱
local notation "𝐟𝐥" => flatten 𝐂 r.program
local notation "𝐬" => plusSeamCands X
local notation "𝐮" => plusRD X 𝐑 𝐞𝐱

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "𝐊₀" => plusKinds 𝐂 r.program
local notation "𝐖" => 𝐂.plusProgram r.program

/-- The C1 variable indices select the local interval of `c1PresOf_eq`
on the actual closed disc with seams. -/
theorem c1DiscJs_mem {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (tD : PlusDiscText X Cp r) (hΔ : tD.IsRoot' (𝐬) root)
    {u : Word} {l : Term Letter 𝐀} {b : Body Letter 𝐀} {p : List Step}
    (hfam : (Disc.local u (some l) b, p) ∈ tD.Δ.family) (j : Fin tD.ps.length) :
    j.val ∈ entryVarIds (entryVarCounts tD.Δ.family) p ↔
      offAt tD.E p + 1 ≤ tD.ps.get j ∧
      tD.ps.get j < offAt tD.E p + 1 + arityC 𝐖 𝐗 (𝐟𝐥 l) := by
  obtain ⟨hv, _, hs⟩ := c1HidTurns_root_facts X H h tD hΔ
  have h₀ : VarsAt (.comp (𝐟𝐥 l) (𝐟𝐥 (b.term 𝐊₀))) (𝐟𝐥 (tD.Δ.term 𝐊₀)) p
      (entryVarBase (entryVarCounts tD.Δ.family) p) := (varPosition_disc 𝐂 r.program hv hs hfam).1
  have h₁ := (varPosition_local 𝐂 r.program hv hs hfam).1
  have he : CExpr.expandVars 𝐗 𝐖 (𝐟𝐥 (tD.Δ.term 𝐊₀)) = some (⟨[],[],tD.E⟩, tD.ps) := tD.hE
  obtain ⟨⟨a,b',el⟩, qs, hl, -⟩ := h₁.expansion he
  rw [entryVarIds_local 𝐂 r.program hv hs hfam he j, h₀.leftOffset he, h₁.arity he hl, arityC_eq 𝐖 hl]

variable (Ω : Type) [Fintype Ω]

/-- The indices printed from the entry and the input, for each station. -/
theorem c1CandJs_exists :
    ∃ js : Program (C1CandIn (plusDataAt X 𝐑 𝐞𝐱) Ω (Input D)) (List ℕ)
      (c1CandBits _ Ω (InputBits D)) LNB,
    ∀ y r root, (H.concrete.pieces.run y.2).outcome = some (r, root) →
      ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (𝐬) root →
        js.run y = entryVarIds (entryVarCounts tD.Δ.family) y.1.2.1.2.2.1 := by
  obtain ⟨js, hjs⟩ := c1DiscJs_exists X H
  let entry := c1CandEntryP (P := plusDataAt X 𝐑 𝐞𝐱) (Ω := Ω) (eI := InputBits D)
  let pos := (projectFirst stepsBits _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp entry))
  refine ⟨js.comp ((projectSecond _ _).fanout pos), ?_⟩
  intro y r root h tD hΔ
  simp only [pos, entry, c1CandEntryP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run]
  exact hjs y.2 r root h tD hΔ _

end SymPlGH.Paper.Section14Record
