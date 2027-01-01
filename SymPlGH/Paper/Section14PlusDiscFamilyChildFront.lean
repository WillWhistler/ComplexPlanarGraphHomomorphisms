module

public import SymPlGH.Paper.Section14PlusDiscFamilyChildRun
public import SymPlGH.Paper.Section14PlusCapRule
public import SymPlGH.Paper.Section14RecordPlusRotLettersKit
public import SymPlGH.Paper.Section14CompositeRegroupGuard

/-! Every front exposed by the actual list consists of line letters at all lifts. -/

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




local notation "𝐥𝐨" => (plusX X 𝐑 𝐞𝐱).letterOf
local notation "𝐔" => plusRD X 𝐑 𝐞𝐱
local notation "𝐀" => Section14Composite.Piece 𝐏
local notation "𝐄" => (𝐔).withMirrors.signature
local notation "𝐅" r:max b:max => (decodeArr 𝐄 (arrBodyItems 𝐂 (Record.program r) 𝐥𝐨 b) [[]]).2.2
local notation "𝐋" x => plusRunList X H.concrete x
local notation "𝐑𝐅" x => plusRunStepLift X H.concrete x
local notation "𝐑𝐎" x => pathOffset (𝐑𝐅 x)

set_option maxHeartbeats 1800000 in
/-- At a closed run, pruning the non-old readouts leaves only old fronts. -/
theorem childRunFrontOld {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {i : ℕ} (hi : i < (𝐋 x).length) :
    ∀ a ∈ (𝐋 x)[i].1.front (plusKinds 𝐂 r.program), a.1 ∈ (𝐂).oldNames := by
  obtain ⟨hcl, -, -, -, hinv, hplus, hsc, hroot, hlt, -, ht⟩ := H.concrete.pieces.outcome_spec h
  have hmem : r ∈ (recordRun D (concreteEntrance X Cp) selectMove H.concrete.ops x).records := by
    obtain ⟨-, -, h3, -⟩ := H.concrete.pieces.run_spec
    exact (h3 x r root h).2.2.2.2.1
  have hroot' : root < r.exprs.length := hroot ▸ hlt
  have ht' : (nodeValue (recordKit X Cp.tagPeriod) r root).tgt = [] := by rw [← hroot]; exact ht
  let leg := Record.discLeg 𝐂 𝐊 r
  have hleg : LegsRead 𝐂 r.program leg := legsRead_stdLegS _ _
  have hH := Record.discHyps_run H (SymPlGH.Paper.Section14Record.detachedReads X) H.concrete.pieces.scalars
    (fun x' => Record.detachedShapes_run H x') x r hmem leg hleg
  have hΔ := plusRunDisc_at X H h
  have hv := childRunRootValid X H h
  obtain ⟨src, tgt, hl, -, hwt, -⟩ := hinv.typed root hroot'
  have hfl := front_len_partsAt leg hH.value hH.noColour hroot' hΔ hl
  rw [hwt.trans ht'] at hfl
  have hf : (plusRunDisc X H.concrete x).front (plusKinds 𝐂 r.program) = [] :=
    List.length_eq_zero_iff.mp hfl
  exact (partsAt_plusDiscList_old 𝐂 leg (plusCatalogue_wiresOld X (routeBlocks X) (routeBanks X))
    hinv.typed hroot' hΔ hv (by rw [hf]; simp) (stations := plusRunStations X H.concrete x)
    (e := (𝐋 x)[i]) (List.getElem_mem hi)).1

set_option maxHeartbeats 1000000 in
theorem childRunFrontLines {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {i : ℕ} (hi : i < (𝐋 x).length) :
    ∀ a ∈ ((𝐋 x)[i].1.front (plusKinds 𝐂 r.program)).map 𝐥𝐨,
      ∀ g, (𝐌).isLine ((𝐓𝐋𝐔).lo g a) := by
  intro a ha g
  exact SymPlGH.Paper.MovingNames.plusLifted_isLine_old X 𝐑 𝐞𝐱 g a
    (plus_front_numbered X 𝐑 𝐞𝐱 𝐂 (fun _ h => h) (childRunFrontOld X H h hi) a ha)

set_option maxHeartbeats 1000000 in
theorem childRunLocalLines {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {i : ℕ} (hi : i < (𝐋 x).length)
    {lam : Option (Term Letter (𝐀))} {b : Body Letter (𝐀)} (hb : ChildBody (𝐋 x)[i].1 false lam b) :
    ∀ a ∈ (decodeArr 𝐄 (arrBodyItems 𝐂 r.program 𝐥𝐨 b) [[]]).2.1, ∀ g, (𝐌).isLine ((𝐓𝐋𝐔).lo g a) := by
  obtain ⟨p, he⟩ := hb
  have hf := childRunFrontLines X H h hi
  rw [he] at hf
  erw [childArr_front 𝐂 r.program 𝐥𝐨 𝐄 b]
  exact hf


end SymPlGH.Paper.Section14Record
