module

public import SymPlGH.Paper.Section14PlusDiscFamilySafeChild
public import SymPlGH.Paper.Section14PlusDiscFamilySafeVisit
public import SymPlGH.Paper.Section14PlusDiscFamilyChildGeom

/-! Actual C1 descendants in the list of the closed run. -/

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

set_option maxHeartbeats 1500000 in
theorem childRunRootValid {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) :
    (plusRunDisc X H.concrete x).Valid (plusKinds 𝐂 r.program) := by
  obtain ⟨hcl, -, -, -, hinv, hplus, hsc, hroot, hlt, -, ht⟩ := H.concrete.pieces.outcome_spec h
  have hmem : r ∈ (recordRun D (concreteEntrance X Cp) selectMove H.concrete.ops x).records := by
    obtain ⟨-, -, h3, -⟩ := H.concrete.pieces.run_spec
    exact (h3 x r root h).2.2.2.2.1
  have hroot' : root < r.exprs.length := hroot ▸ hlt
  have hsc' : r.ScalarsOnce root H.concrete.pieces.scalars := scalarsOnce_of hinv.exprBackward hcl hroot' hsc
  have hf : (([] : List ℕ), ([] : List (List RItem)), root) ∈ r.faces := by rw [hcl.2.2.2]; simp
  have ht' : (nodeValue (recordKit X Cp.tagPeriod) r root).tgt = [] := by rw [← hroot]; exact ht
  exact (Section14ConcreteParts.compositeLemma_discLeg_of_discAt H H.concrete.pieces.scalars
    x r hmem _ hf ht' hsc' _ (plusRunDisc_at X H h)).valid

/-- The parent entry supplies its own offset and reach, on every input. -/
theorem childRunParent (x : Input D) (i : ℕ) (hi : i < (𝐋 x).length) :
    let e := (𝐋 x)[i]
    (e.1, e.2.1) ∈ discPrunedFamily (plusRunLeaf X) (plusRunDisc X H.concrete x) ∧
    e.2.2.1 = (𝐑𝐎 x) e.2.1 ∧ (𝐓𝐋𝐔).Reached (𝐌) e.2.2.1 e.2.2.2 := by
  intro e
  have h := mem_plusDiscList.mp (show (e.1,e.2.1,e.2.2) ∈ plusDiscList (plusRunDisc X H.concrete x)
    (plusRunLeaf X) (plusRunStations X H.concrete x) from List.getElem_mem hi)
  exact ⟨h.1, (mem_reachedAt 𝐓𝐋𝐔 𝐌).mp h.2⟩

set_option maxHeartbeats 1800000 in
/-- No geometry assumptions about the body or any individual child are required.
This includes an absorbed pairing with a leading leg. -/
theorem childRunGeometry {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {i : ℕ} (hi : i < (𝐋 x).length) {pair : Bool} {lam : Option (Term Letter (𝐀))} {b : Body Letter (𝐀)}
    (hb : ChildBody (𝐋 x)[i].1 pair lam b) (j : Fin (𝐅 r b).holes) :
    let e := (bodyDiscPaths b).getD j.val (.bend [], [])
    let q := childArmPos pair lam.isSome e.2
    let pp := (𝐋 x)[i].2.1 ++ q
    q ≠ [] ∧ (e.1, pp) ∈ discPrunedFamily (plusRunLeaf X) (plusRunDisc X H.concrete x) ∧
      c1FrontLifts (𝐓𝐋𝐔).σ (𝐋 x)[i].2.2.1 (𝐅 r b) j = (𝐑𝐎 x) pp := by
  obtain ⟨hm, he, -⟩ := childRunParent X H x i hi
  rw [he]
  simp only [plusRunStepLift, h]
  exact childC1Geometry 𝐂 r.program (𝐓𝐋𝐔).σ 𝐥𝐨 𝐄 (plusRunLeaf X) (childRunRootValid X H h) hm hb j

set_option maxHeartbeats 1500000 in
/-- The only remaining test on a child is reach at the very lift in the arrangement. -/
theorem childRunIndex_iff {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {i : ℕ} (hi : i < (𝐋 x).length) {pair : Bool} {lam : Option (Term Letter (𝐀))} {b : Body Letter (𝐀)}
    (hb : ChildBody (𝐋 x)[i].1 pair lam b) (j : Fin (𝐅 r b).holes) (c : Fin (𝐌).blocks) :
    let e := (bodyDiscPaths b).getD j.val (.bend [], [])
    let q := childArmPos pair lam.isSome e.2
    let pp := (𝐋 x)[i].2.1 ++ q
    let ρ := c1FrontLifts (𝐓𝐋𝐔).σ (𝐋 x)[i].2.2.1 (𝐅 r b) j
    plusRunIndex X H.concrete x pp (ρ, c) < i ↔ (𝐓𝐋𝐔).Reached (𝐌) ρ c := by
  intro e q pp ρ
  obtain ⟨hn, hm, hoff⟩ := childRunGeometry X H h hi hb j
  exact (safeC1Child_iff X H.concrete hi hn hm (ρ, c)).trans ⟨fun h' => h'.2, fun hr => ⟨hoff, hr⟩⟩


end SymPlGH.Paper.Section14Record
