module

public import SymPlGH.Paper.Section14PlusC1PresLocal
public import SymPlGH.Paper.Section14PlusC1HprogFinal
public import SymPlGH.Paper.Section14PlusC1KeyNums
public import SymPlGH.Paper.Section14PlusC1StartSort
public import SymPlGH.Paper.Section14PlusC1BankSeam

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
open SymPlGH.Record.Direct.CompileProg (NB BB TB ifProgram ifProgram_run)
open SymPlGH.Paper.Section14Composite
open SymPlGH.Evaluation.Summation SymPlGH.Paper.StepsDiscs

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)
  [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)]

attribute [local irreducible] routeKeyData c1TiP

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks

/-- The inputs of the programs of an entry. -/
local notation "𝐉" => (ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎)) × Input D
/-- The encoding of the inputs of the programs of an entry. -/
local notation "𝐈𝐁" => prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _)))
  (InputBits D)

variable (legPosP : Program (Input D × ℕ) (List ℕ) (prodBitEncoding (InputBits D) NB) (listBitEncoding NB))
  (lamC : Program (Input D × ℕ) (CExpr (plusRD X (routeTyping X) (concExtra X)).signature)
    (prodBitEncoding (InputBits D) NB) compressBits)
  (csP : Program (Input D) (List (List Step × ℕ)) (InputBits D) (listBitEncoding (prodBitEncoding stepsBits NB)))
  (posP : Program (Input D × ℕ) (List Step) (prodBitEncoding (InputBits D) NB) stepsBits)
  (kD : Program (Input D) (List CToken) (InputBits D) TB)
  (fP : Program (Input D × ℕ) ℕ (prodBitEncoding (InputBits D) NB) NB)
  (jsD : Program (Input D × List Step) (List ℕ) (prodBitEncoding (InputBits D) stepsBits)
    (listBitEncoding natBitEncoding))

/-- The key program of the entries of Rule 1. -/
local notation "𝐊𝐅" => c1KeyFinP' X H legPosP lamC csP posP kD fP jsD (c1CapLegP₀ X H) (c1HidQ1P X H)

/-- The data of the root. -/
local notation "rd" => plusRootRunOf X H.concrete (rotT := (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))) (rotD := (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)) (s₁ := s₁) (hS := (fun _ _ _ h => plusDiscText_starts H h))

/-- The entry at `t`. -/
local notation "𝐋𝐭" x:max t:max ht:max => (plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht
/-- The closed text of the data of the root. -/
local notation "𝐭𝐃" x:max r:max tT:max => (rd x r tT).tD
/-- The keys of the expansion of a record. -/
local notation "𝐤𝐓" r:max => Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) (rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))) r
/-- The keys of the disc of the root with seams. -/
local notation "𝐤𝐃" r:max root:max => Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r (rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) root

/-- The entry at `t` with its index and the input: the input of the programs of the entry. -/
local notation "𝐲" x:max t:max ht:max => (((t, plusRunEntry' X H.concrete (plusSeamCands X) x
  ((plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht)), x) : 𝐉)
/-- The entries of the hidden turns and of the legs printed at the entry. -/
local notation "𝐐" x:max t:max ht:max => (c1KeyQ1P' X H legPosP (c1CapLegP₀ X H) (c1HidQ1P X H)).run (𝐲 x t ht)
/-- The pair indices printed at the entry. -/
local notation "𝐓𝐈" x:max t:max ht:max => (c1LegTiP X H legPosP lamC csP posP kD fP).run (𝐲 x t ht)
/-- The variables of `T` at the variables of the local tensor of the entry. -/
local notation "𝐉𝐒" x:max r:max root:max tT:max p:max =>
  (entryVarIds (entryVarCounts (plusRunDisc' X H.concrete (plusSeamCands X) x).family) p).map
    (c1VarIdxT (𝐤𝐓 r) (𝐤𝐃 r root) (PlusClosedText.ps tT).length)
/-- The place of the first code at a start in the name component of a key. -/
local notation "𝐏𝟏" ti:max js:max => (List.length (List.filter (fun i => i % 2 == 0) ti)) +
  (List.length (List.filter (fun i => i % 2 == 1) ti)) + List.length js

open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run lengthProgram lengthProgram_run wordLens)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP_run)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐀" => Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X))
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐭𝐥" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
local notation "𝐪𝐏" => c1KeyQ1P' X H legPosP (c1CapLegP₀ X H) (c1HidQ1P X H)
local notation "𝐭𝐏" => c1LegTiP X H legPosP lamC csP posP kD fP
local notation "𝐣𝐏" => c1EntJsTP X H jsD kD
local notation "𝐥𝐏" => lamC.comp (c1XtP X H)
local notation "𝐰𝐏" => (legFvRootLensP X H).comp (projectSecond _ (InputBits D))

variable (r₁ r₂ r' Kp M : ℕ) [NeZero r'] (s₀ : (𝐓𝐃).sorts) (s₁ : Fin 𝐝)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

/-- The sorts of the starts of the hidden turns, in the same order as the printed key. -/
def c1HidStartSortsP : Program 𝐉 (List (𝐓𝐃).sorts) 𝐈𝐁 (listBitEncoding (finTypeBits _)) :=
  mapWithProgram (c1HidQ1P X H) ((c1StartSortP X H s₀).comp
    (((projectSecond _ (InputBits D)).comp (projectSecond (prodBitEncoding OccB NB) 𝐈𝐁)).fanout
      ((projectSecond OccB NB).comp (projectFirst (prodBitEncoding OccB NB) 𝐈𝐁))))

theorem c1HidStartSortsP_run (y : 𝐉) {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run y.2).outcome = some (r, root)) (tT : PlusClosedText X Cp r) :
    (c1HidStartSortsP X H s₀).run y =
      ((c1HidQ1P X H).run y).map fun e => c1StartSort X tT s₀ e.2 := by
  simp only [c1HidStartSortsP, mapWithProgram_run, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, c1StartSortP_run X H s₀ h tT]

/-- Read a prescription from the local tensor and the data of the key with names. -/
def c1PresEntryP : Program (ℕ × (ℕ × 𝐉)) (Option (Fin 𝐭𝐥)) (prodBitEncoding NB (prodBitEncoding NB 𝐈𝐁))
    (optionBitEncoding (finBitEncoding 𝐭𝐥)) :=
  c1PresLP X (𝐥𝐏) (𝐰𝐏) (c1HidLJP X H) (c1HidStartSortsP X H s₀)
    (c1NAP X 𝐪𝐏) (c1NNP 𝐪𝐏 𝐭𝐏 𝐣𝐏) (lengthProgram 𝐭𝐏) (c1P1P 𝐭𝐏 𝐣𝐏)
    r₁ r₂ r' (Kp + M + 1) (NeZero.pos r') (Nat.succ_pos _) s₀

/-- Each further variable and each hidden turn has a place in the name component. -/
theorem c1PresEntryP_bounds (y : 𝐉) :
    (c1NNP 𝐪𝐏 𝐭𝐏 𝐣𝐏).run y = (𝐊𝐅.run y).2.length ∧
    (c1NNP 𝐪𝐏 𝐭𝐏 𝐣𝐏).run y = (𝐭𝐏.run y).length + (𝐣𝐏.run y).length + (𝐪𝐏.run y).length := by
  rw [c1NNP_run X, c1KeyFinP'_run, c1NamesP'_run]
  exact ⟨rfl, by rw [c1KeyT_snd_length, List.length_append, List.length_map, Nat.add_assoc]⟩


end SymPlGH.Paper.Section14Record
