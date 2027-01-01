module
public import SymPlGH.Paper.Section14PlusDiscFamilyVarProg
public import SymPlGH.Paper.Section14PlusDiscFamilyLocalTurnOn
public import SymPlGH.Paper.Section14PlusDiscFamilySeamConcrete

/-! The C1 variable program on the actual root of the disc with seams (Lemma 14.36). -/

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

/-- The list of all variable counts in the root with seams, in preorder,
and the list of the kinds of all its variables. -/
theorem discVarPrograms_exists :
    ∃ cs : Program (Input D) (List (List Step × ℕ)) (InputBits D) (listBitEncoding (prodBitEncoding stepsBits NB)),
    ∃ ks : Program (Input D) (List (Option (Fin (𝐮).letters))) (InputBits D) (listBitEncoding (optionBitEncoding (finBitEncoding (𝐮).letters))),
    (∀ x, ((cs.run x).map Prod.snd).sum = (ks.run x).length) ∧
    ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (𝐬) root →
        cs.run x = entryVarCounts tD.Δ.family ∧
        ks.run x = CExpr.varKinds (𝐟𝐥 (Disc.term (plusKinds 𝐂 r.program) tD.Δ)) := by
  obtain ⟨toksP, htoks⟩ := discRootToksS_exists X H.concrete (𝐬) H.mapCosts
    (detTreeP 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X) (discLegCOf (Cp := Cp) X) (discLegCP_run X))
    (fun i t w ts c m hc hb hm => detTreeP_run 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X)
      (discLegCOf (Cp := Cp) X) (discLegCP_run X) i t w ts c hc hb m hm)
  refine ⟨entryVarCountsP toksP (plusDiscWsP X H.concrete), entryVarKindsP toksP (plusDiscWsP X H.concrete),
    entryVarKindsP_length _ _, ?_⟩
  intro x r root h tD hΔ
  obtain ⟨ds, hds, hr⟩ := sDiscAtS_of_discAt' X H.concrete (𝐬) h (Δ := tD.Δ) hΔ
  have ht := htoks x r root h ds hds
  have hw := plusDiscWsP_run X H.concrete h
  obtain ⟨hv, _, hs⟩ := c1HidTurns_root_facts X H h tD hΔ
  refine ⟨?_, entryVarKindsP_root _ _ x hr ht hw hv hs⟩
  rw [entryVarCountsP_run _ _ x hr ht hw, discPrunedFamily_nopr]

/-- A C1 query asks only for a position. Its result uses the indices of the
actual closed text, independent of the lengths of its expanded strings. -/
theorem c1DiscJs_exists :
    ∃ js : Program (Input D × List Step) (List ℕ) (prodBitEncoding (InputBits D) stepsBits) LNB,
    ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ tD : PlusDiscText X Cp r, tD.IsRoot' (𝐬) root →
      ∀ p, js.run (x,p) = entryVarIds (entryVarCounts tD.Δ.family) p := by
  obtain ⟨cs, ks, hl, hc⟩ := discVarPrograms_exists X H
  let xP := projectFirst (InputBits D) stepsBits
  let pP := projectSecond (InputBits D) stepsBits
  refine ⟨entryVarIdsP (cs.comp xP) pP (ks.comp xP), ?_⟩
  intro x r root h tD hΔ p
  have hb : ((((cs.comp xP).run (x,p)).map Prod.snd).sum) ≤ ((ks.comp xP).run (x,p)).length := by
    simpa only [Program.comp_run, xP, projectFirst_run] using (hl x).le
  rw [entryVarIdsP_run_total _ _ _ _ hb, Program.comp_run]
  simp only [xP, pP, projectFirst_run, projectSecond_run, (hc x r root h tD hΔ).1]

end SymPlGH.Paper.Section14Record
