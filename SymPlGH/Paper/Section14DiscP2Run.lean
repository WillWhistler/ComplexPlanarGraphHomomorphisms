module

public import SymPlGH.Paper.Section14DiscP2
public import SymPlGH.Paper.Section14DiscLocalPieces
public import SymPlGH.Paper.Section14DiscAtomShapesRoot
public import SymPlGH.Paper.Section14CompositeLemmaDiscLeg
public import SymPlGH.Paper.Section14CompositeDetachedShapesRun
public import SymPlGH.Paper.Section14RecordPlusDatumFacts
public import SymPlGH.Paper.Section14RecordPlusDatumWords
public import SymPlGH.Paper.Section14RecordPlusValueScalars
public import SymPlGH.Paper.Section14RecordPlusRunsInvW
public import SymPlGH.Paper.Section14RecordTableLedgerRun

/-!
# Every turn off the colour wires is linked to a variable, at the run (Section 14.10, Lemma 14.55)

At the closed record `r` of the outcome of the run of Lemma 14.23 at the matrix of the datum, read with the legs of
the discs (`Record.discLeg`), the disc `Δ` of the root has the properties of Lemma 14.43; its parts have their blocks
and shapes (`atomShapes_root`); the record has the hypotheses of the value, its runs end at the markers
(`plusRunInvW_closed`), and every fixed scalar is taken out once (`scalarsOnce_of`). So every turn letter of the
expansion along the discs off the colour wires is linked to a variable (`p2_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open (OpenKit)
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
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

/-- **The facts of the closed record of an outcome of the run** that the marking of the wires needs: it is a record
of the run, read with the legs of its discs it has the hypotheses of the discs, its root is a node of the
expressions whose disc has the properties of Lemma 14.43, and its runs end at the markers. -/
theorem p2_run_facts {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) {Δ}
    (hΔ : Record.discAt (concreteCat X) (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
      (recordKit X Cp.tagPeriod) r root = some Δ) :
    Record.DiscHyps (concreteCat X) (routeTable X (routeTyping X)).alphabet.dim (recordKit X Cp.tagPeriod)
        (routeBlocks X).wl H.concrete.pieces.scalars
        (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) r ∧
      r.rootNode = root ∧ root < r.exprs.length ∧
      Record.CompositeLemma (concreteCat X) (recordKit X Cp.tagPeriod) H.concrete.pieces.scalars r root
        (concreteLegBound X + 2 + concreteLegBound X) (concreteLegBound X + 2 + concreteLegBound X) Δ ∧
      Record.RunsArcs (concreteCat X) (recordKit X Cp.tagPeriod) r := by
  obtain ⟨hcl, -, -, -, hinv, hplus, hsc, hroot, hlt, -, ht⟩ := H.concrete.pieces.outcome_spec h
  have hmem : r ∈ (recordRun D (concreteEntrance X Cp) selectMove H.concrete.ops x).records := by
    obtain ⟨-, -, h3, -⟩ := H.concrete.pieces.run_spec
    exact (h3 x r root h).2.2.2.2.1
  have hleg : LegsRead (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) :=
    legsRead_stdLegS _ _
  have hH := Record.discHyps_run H (SymPlGH.Paper.Section14Record.detachedReads X) H.concrete.pieces.scalars
    (fun x' => Record.detachedShapes_run H x') x r hmem _ hleg
  have hroot' : root < r.exprs.length := hroot ▸ hlt
  have hsc' : r.ScalarsOnce root H.concrete.pieces.scalars := scalarsOnce_of hinv.exprBackward hcl hroot' hsc
  have hf : (([] : List ℕ), ([] : List (List RItem)), root) ∈ r.faces := by rw [hcl.2.2.2]; simp
  have ht' : (nodeValue (recordKit X Cp.tagPeriod) r root).tgt = [] := by rw [← hroot]; exact ht
  exact ⟨hH, hroot, hroot', Section14ConcreteParts.compositeLemma_discLeg_of_discAt H _ x r hmem _ hf ht' hsc' Δ hΔ,
    (plusRunInvW_closed hcl hplus.runs).1⟩

local notation "𝐂" => concreteCat X
local notation "𝐊" => recordKit X Cp.tagPeriod

/-- **The parts of the root of the closed record of an outcome of the run have their blocks and shapes**, read with
the legs of its discs. -/
theorem p2_run_shapes {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) {Δ}
    (hΔ : Record.discAt 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐊 r root = some Δ) :
    StartBlocks 𝐂 r.program (flatten 𝐂 r.program (Disc.term (plusKinds 𝐂 r.program) Δ)) ∧
      AtomShapes 𝐂 r.program (Disc.term (plusKinds 𝐂 r.program) Δ) := by
  obtain ⟨hH, -⟩ := p2_run_facts H h hΔ
  have hF := atomShapes_root 𝐂 𝐊 r (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program)
    hH.value.back hH.value.below (fun t w m hm hs => by
      have e := (hH.value.laws.detached r.program t w).1
      rw [hs] at e
      cases e
      exact hH.value.spells _ hm t w rfl) root
  exact ⟨hF.1.1 Δ hΔ, hF.2.1 Δ hΔ⟩

/-- **Every turn letter of the expansion along the disc of the root off the colour wires is linked to a variable**
(Lemma 14.55) at the closed record of an outcome of the run, read with the legs of its discs. -/
theorem p2_run {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D} {r : Record}
    {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) {Δ}
    (hΔ : Record.discAt 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐊 r root = some Δ)
    (letterCup : ∀ a : Letter, OExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature []
      [(plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf a,
        (plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf (dualLetter a)]) :
    ∀ x₁ k, (x₁, k) ∈ turnLetters (plusDataKit X (routeBlocks X) (routeBanks X)).X (𝐂.plusProgram r.program)
        letterCup plusTabTurns (flatten 𝐂 r.program (Disc.term (plusKinds 𝐂 r.program) Δ)) 0 0 →
      ¬ ColourTurnC 𝐂 r.program (flatten 𝐂 r.program (Disc.term (plusKinds 𝐂 r.program) Δ)) x₁ →
        VarLinked (𝐂.plusProgram r.program) (flatten 𝐂 r.program (Disc.term (plusKinds 𝐂 r.program) Δ)) x₁ := by
  obtain ⟨hH, hroot, hlt, hCL, hW⟩ := p2_run_facts H h hΔ
  obtain ⟨hD, hA⟩ := p2_run_shapes H h hΔ
  obtain ⟨E, ps, hE⟩ := hCL.value
  have hinj := plusCatalogue_lettersApart X (routeBlocks X) (routeBanks X)
  have hl := plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program
  have hx := startBlocks_colTablesAt 𝐂 r.program hD
  have hs : SlotsOK 𝐂 r.program (leavesFrom (flatten 𝐂 r.program (Disc.term (plusKinds 𝐂 r.program) Δ)) 0)
      (flatten 𝐂 r.program (Disc.term (plusKinds 𝐂 r.program) Δ)) 0 [] [] :=
    blocks_slotsOK hinj hl (leavesFrom_nodup _ 0)
      (fun c o U V hB hsub ht => wrapOcc_slotsOK hinj hl (leavesFrom_nodup _ 0) c o U V hB hsub ht)
      (startBlocks_blocksOf 𝐂 r.program hD) 0 (fun e he => he) (hx 0) ⟨E, ps, hE.1⟩
  have hcol := colour_runJoins hs
  exact p2_of_record 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐊 r hH.value hH.noColour (route_rotLaws X Cp.tagPeriod)
    (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X) r.program) hH.covered hW
    (plusCatalogue_lettersApart X (routeBlocks X) (routeBanks X))
    (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program) hroot hlt hΔ hE.1 hD hA
    (fun a o x₀ ha hsa hg => localPiece_clear hinj x₀ hcol ha hsa hg)
    (fun a o ha hsa => localPiece_turnColour hinj (hx 0) ha hsa) letterCup

end Route

end SymPlGH.Paper.Section14Composite
