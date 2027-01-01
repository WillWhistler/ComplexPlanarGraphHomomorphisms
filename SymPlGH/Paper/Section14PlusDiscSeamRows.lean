module

public import SymPlGH.Paper.Section14PlusDiscFamilyRowAll
public import SymPlGH.Paper.Section14PlusDiscGeomSeamSound

/-!
# The pruned family of the disc with seams of the root and its rows (Lemma 14.36)

The list of the disc segment of the fold at the disc with seams of the root (`Record.discAt'`): the root disc, its
wrap keys (`Record.wrapKeys'`), the stations and the list of rows, and the uniform list of entries, given the program
of the entries at the disc with seams (`DiscStationEntries'`) and that the disc with seams of the root exists on every
input with an outcome (`RootDisc'`).
-/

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

variable (S : Section14Concrete X Cp) (cands : Bool → List Letter)

local notation "𝐏" => plusDataAt X 𝐑 𝐞𝐱
local notation "𝐃𝐱" => Disc Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)
local notation "𝐎" => Equiv.Perm 𝐕 × Fin (𝐌).blocks

open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)

local notation "𝐬₀" => reachedAt 𝐓𝐋𝐔 𝐌 1

/-- The root with seams used for indexing the fold. At a missing outcome use the fixed empty bend. -/
def plusRunDisc' (x : Input D) : 𝐃𝐱 :=
  match (S.pieces.run x).outcome with
  | none => .bend []
  | some (r, root) => (Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) cands 𝐊 r root).getD (.bend [])

/-- Wrap keys for the same root with seams. -/
def plusRunWrapKeys' (x : Input D) : List (List Step × WrapKey) :=
  match (S.pieces.run x).outcome with
  | none => []
  | some (r, root) => Record.wrapKeys' 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) cands root 0

/-- The root with seams determines the lift function of an input. -/
def plusRunStepLift' (x : Input D) : List Step → Equiv.Perm 𝐕 :=
  match (S.pieces.run x).outcome with
  | none => fun _ => 1
  | some (r, _) => plusRootStepLift X r ((plusRunDisc' X S cands x).term (plusKinds 𝐂 r.program))

/-- Precisely the reached stations at the right offset of a position of the family with seams. -/
def plusRunStations' (x : Input D) : 𝐃𝐱 → List Step → List (𝐎) :=
  plusStations 𝐓𝐋𝐔 𝐌 (plusRunStepLift' X S cands x)

/-- The list indexing the disc segment of the fold at the root with seams. -/
def plusRunList' (x : Input D) : List (𝐃𝐱 × List Step × (𝐎)) :=
  plusDiscList (plusRunDisc' X S cands x) (plusRunLeaf X) (plusRunStations' X S cands x)

theorem plusRunStations'_root (x : Input D) :
    plusRunStations' X S cands x (plusRunDisc' X S cands x) [] = reachedAt 𝐓𝐋𝐔 𝐌 1 :=
  plusStations_root _ _ _ _

/-- **The disc with seams of the root exists** on every input with an outcome. -/
def RootDisc' : Prop :=
  ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
    (Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) cands 𝐊 r root).isSome

theorem plusRunDisc'_eq {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    {Δ : 𝐃𝐱} (hΔ : Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) cands 𝐊 r root = some Δ) : plusRunDisc' X S cands x = Δ := by
  simp only [plusRunDisc', h, hΔ, Option.getD_some]

theorem plusRunDisc'_at (hR : RootDisc' X S cands) {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) :
    Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) cands 𝐊 r root = some (plusRunDisc' X S cands x) := by
  obtain ⟨Δ, hΔ⟩ := Option.isSome_iff_exists.mp (hR x r root h)
  rw [hΔ, plusRunDisc'_eq X S cands h hΔ]

/-- The row of the station list at the root with seams before choosing shapes and earlier rows. -/
def plusRunEntry' (x : Input D) (k : 𝐃𝐱 × List Step × (𝐎)) : DiscEntry 𝐏 × (𝐎) :=
  (discEntryOf (plusRunWrapKeys' X S cands x) (k.1, k.2.1), k.2.2)

/-- A missing outcome contributes the fixed stations at the empty bend. -/
theorem plusRunList'_none {x : Input D} (h : (S.pieces.run x).outcome = none) :
    plusRunList' X S cands x = (𝐬₀).map (fun ω => (.bend [], [], ω)) := by
  simp [plusRunList', plusDiscList, plusRunDisc', h, discPrunedFamily, plusRunStations', plusStations]

theorem plusRunList'_none_eq {x : Input D} (h : (S.pieces.run x).outcome = none) :
    plusRunList' X S cands x = plusRunList X S x := by
  rw [plusRunList'_none X S cands h, plusRunList_none X S h]

/-- **The program of the entries at the disc with seams of the root**: on every input with an outcome, the rows of the
pruned family of the disc with seams at their reached stations, with the keys of the wraps in the family with
seams. -/
def DiscStationEntries' : Prop :=
  ∃ p : Program (Input D) (List (DiscEntry (plusDataAt X 𝐑 𝐞𝐱) × (Equiv.Perm 𝐕 × Fin (𝐌).blocks)))
      (InputBits D) (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))),
    ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
      ∀ Δ, Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) cands 𝐊 r root = some Δ →
        p.run x =
          (plusDiscList Δ (readCapLeaf (fun a : Letter => a.1 ∈ 𝐂.oldNames))
            (plusStations 𝐓𝐋𝐔 𝐌 (plusRootStepLift X r (Δ.term (plusKinds 𝐂 r.program))))).map
            fun k => (discEntryOf (Record.wrapKeys' 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) cands root 0) (k.1, k.2.1), k.2.2)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- **The uniform list of entries at the root with seams**, including inputs without an outcome. -/
theorem plusRunEntries'_exists (hE : DiscStationEntries' X S cands) (hR : RootDisc' X S cands) :
    ∃ p : Program (Input D) (List (DiscEntry 𝐏 × (𝐎))) (InputBits D)
      (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))),
      ∀ x, p.run x = (plusRunList' X S cands x).map (plusRunEntry' X S cands x) := by
  obtain ⟨ep, he⟩ := hE
  let fallback : List (DiscEntry 𝐏 × (𝐎)) := (𝐬₀).map fun ω => (discEntryOf [] (.bend [], []), ω)
  refine ⟨ifProgram (plusHasTextP X S) ep (constant _ _ fallback), ?_⟩
  intro x
  rw [ifProgram_run, plusHasTextP_run, plusFoldText_isSome]
  rcases h : (S.pieces.run x).outcome with _ | ⟨r, root⟩
  · rw [plusRunList'_none X S cands h]
    simp [fallback, plusRunEntry', plusRunWrapKeys', h, constant_run, Function.comp_def]
  · have hΔ := plusRunDisc'_at X S cands hR h
    unfold plusRunEntry'
    simp only [Option.isSome_some, ↓reduceIte, he x r root h _ hΔ, plusRunList', plusRunLeaf,
      plusRunStations', plusRunStepLift', plusRunWrapKeys', h]

end SymPlGH.Paper.Section14Record
