module

public import SymPlGH.Paper.Section14PlusC1ItemsQP
public import SymPlGH.Paper.Section14PlusC1KeyFinalLeg
public import SymPlGH.Paper.Section14PlusC1StartSort
public import SymPlGH.Paper.Section14PlusC1LegKsP

/-! # The occurrence decoder at the legs of an entry of Rule 1 -/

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
open SymPlGH.Record.Direct.CompileProg (NB BB TB)
open SymPlGH.Paper.MovingNames
open SymPlGH.Record.Direct.CoreProg (wordLens mapWithProgram mapWithProgram_run entProgram entProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

set_option quotPrecheck false
set_option hygiene false
/-- The stations. -/
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks
/-- The inputs of the programs of an entry. -/
local notation "𝐉" => (ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D
/-- The encoding of the inputs of the programs of an entry. -/
local notation "𝐈𝐁" => prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _)))
  (InputBits D)
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝐀" => Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X))
local notation "𝐋" => plusRunList' X H.concrete (plusSeamCands X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐄" => (𝐔).withMirrors.signature
local notation "𝐃𝐠" => Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r

variable (legPosP : Program (Input D × ℕ) (List ℕ) (prodBitEncoding (InputBits D) NB) (listBitEncoding NB))
  (lamC : Program (Input D × ℕ) (CExpr (plusRD X (routeTyping X) (concExtra X)).signature)
    (prodBitEncoding (InputBits D) NB) compressBits)
  (csP : Program (Input D) (List (List Step × ℕ)) (InputBits D) (listBitEncoding (prodBitEncoding stepsBits NB)))
  (posP : Program (Input D × ℕ) (List Step) (prodBitEncoding (InputBits D) NB) stepsBits)
  (kD : Program (Input D) (List CToken) (InputBits D) TB)
  (fP : Program (Input D × ℕ) ℕ (prodBitEncoding (InputBits D) NB) NB)
  (jsD : Program (Input D × List Step) (List ℕ) (prodBitEncoding (InputBits D) stepsBits)
    (listBitEncoding natBitEncoding))
  (capLegP : Program (𝐉 × ℕ) (ℕ × ℕ) (prodBitEncoding 𝐈𝐁 NB) (prodBitEncoding NB NB))
  (q1L : Program 𝐉 (List ((ℕ × List (ℕ × ℕ) × ℕ) × ℕ)) 𝐈𝐁 (listBitEncoding (prodBitEncoding OccB NB)))


open SymPlGH.Record.Direct.CoreProg (lengthProgram lengthProgram_run)

set_option maxHeartbeats 500000
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐪𝐏" => c1KeyQ1P' X H legPosP capLegP q1L
local notation "𝐭𝐏" => c1LegTiP X H legPosP lamC csP posP kD fP
local notation "𝐣𝐏" => c1EntJsTP X H jsD kD
local notation "𝐤𝐏" => c1KeyFinP' X H legPosP lamC csP posP kD fP jsD capLegP q1L
local notation "𝐛𝐏" => c1Q1BaseP X q1L
local notation "𝐥𝐏" => legPosP.comp (c1EntXTP X)

variable (s₀ : (𝐓𝐃).sorts) (Kp M : ℕ)

/-- The sort of the start at the entry of the letter printed for a leg. -/
def c1LegStartSortP : Program (𝐉 × ℕ) (𝐓𝐃).sorts (prodBitEncoding 𝐈𝐁 NB) (finTypeBits _) :=
  let xP := (projectSecond _ (InputBits D)).comp (projectFirst 𝐈𝐁 NB)
  let vP := (projectSecond OccB NB).comp ((c1Q1DescP X H.concrete).comp (xP.fanout capLegP))
  (c1StartSortP X H s₀).comp (xP.fanout vP)

theorem c1LegStartSortP_run (y : 𝐉) {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run y.2).outcome = some (r,root)) (tT : PlusClosedText X Cp r) (m : ℕ) :
    (c1LegStartSortP X H capLegP s₀).run (y,m) =
      c1StartSort X tT s₀ ((c1Q1DescP X H.concrete).run (y.2, capLegP.run (y,m))).2 := by
  simp only [c1LegStartSortP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run]
  rw [c1StartSortP_run X H s₀ (x := y.2) (r := r) (root := root) h tT]

local notation "𝐬𝐏" => c1LegStartSortP X H capLegP s₀
local notation "𝐤𝐬𝐏" => c1LegKsP X (𝐥𝐏) (legFvRootP X H) (lengthProgram (𝐛𝐏)) (𝐬𝐏)

/-- The bounded data for the key program with one cap letter per leg. The offset is the number
of entries of the hidden turns, zero for a local body without a local tensor. -/
def c1ExFinQP : Program 𝐉 (C1LegExQ X (c1LegDk X) Kp M) 𝐈𝐁 (finTypeBits _) :=
  c1LegExQP X (c1LegDk X) Kp M (𝐤𝐬𝐏) (𝐪𝐏) (𝐭𝐏) (𝐣𝐏)

local notation "𝐞𝐏" => c1ExFinQP X H legPosP lamC csP posP kD fP jsD capLegP q1L s₀ Kp M
local notation "𝐏𝟏" ti:max js:max => (List.length (List.filter (fun i => i % 2 == 0) ti)) +
  (List.length (List.filter (fun i => i % 2 == 1) ti)) + List.length js

theorem c1ExFinQP_run (y : 𝐉) {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run y.2).outcome = some (r,root)) (tT : PlusClosedText X Cp r)
    (fv ps : List ℕ) (hlp : legPosP.run (y.2, y.1.1) = ps)
    (hfv : ∀ m ∈ ps, (legFvRootP X H).run (y,m) = fv.getD m 0)
    (hl : ps.length ≤ c1LegDk X)
    (ha : (c1Q1Atoms X ((𝐪𝐏).run y)).length ≤ Kp) (hn : ((𝐤𝐏).run y).2.length ≤ M) :
    c1LegExQ_val X ((𝐞𝐏).run y) =
      (c1LegKs X H.concrete (fun m => capLegP.run (y,m)) tT s₀ y.2 ((𝐛𝐏).run y).length fv ps,
       (c1Q1Atoms X ((𝐪𝐏).run y)).length, ((𝐤𝐏).run y).2.length, 𝐏𝟏 ((𝐭𝐏).run y) ((𝐣𝐏).run y)) := by
  have hp : (𝐥𝐏).run y = ps := by
    simp only [Program.comp_run, c1EntXTP, Program.fanout_run, projectFirst_run, projectSecond_run]
    exact hlp
  have hs := c1LegKsP_run X (𝐥𝐏) (legFvRootP X H) (lengthProgram (𝐛𝐏)) (𝐬𝐏)
    H.concrete (fun m => capLegP.run (y,m)) tT s₀ y.2 y fv (by rw [hp]; exact hfv)
    (fun m _ => c1LegStartSortP_run X H capLegP s₀ y (r := r) (root := root) h tT m)
  rw [hp, lengthProgram_run] at hs
  have hq : ((𝐪𝐏).run y).length = ((𝐛𝐏).run y).length + ps.length := by
    simp only [c1KeyQ1P', appP_run, c1Q1LegsP', mapWithProgram_run, hp, List.length_append, List.length_map]
  have hbounds := c1LegKs_bounds X H.concrete (fun m => capLegP.run (y,m)) tT s₀ y.2 ((𝐛𝐏).run y).length fv ps
  rw [c1KeyFinP'_run X H legPosP lamC csP posP kD fP jsD capLegP q1L y,
    c1NamesP'_run X H legPosP kD jsD capLegP q1L y] at hn ⊢
  have hm₁ : ((𝐤𝐬𝐏).run y).length ≤ c1LegDk X := by rw [hs, hbounds.1]; exact hl
  have hm₂ : ∀ u ∈ (𝐤𝐬𝐏).run y, u.1 ≤ ((𝐪𝐏).run y).length := by rw [hq, hs]; exact hbounds.2
  have hval := c1LegExQP_run X (c1LegDk X) Kp M (𝐤𝐬𝐏) (𝐪𝐏) (𝐭𝐏) (𝐣𝐏) y hm₁ hm₂ ha hn
  rw [hs] at hval
  exact hval


end SymPlGH.Paper.Section14Record
