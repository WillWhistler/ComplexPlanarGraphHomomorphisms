module

public import SymPlGH.Paper.Section14PlusXcnSpec
public import SymPlGH.Paper.Section14PlusC1BandCupOwn
public import SymPlGH.Paper.Section14PlusWrapCrossCupLetter

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB)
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
  {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝐂𝐏" => concreteCataloguePrograms X
local notation "𝐊𝐏" => datumKitPrograms X Cp.tagPeriod
local notation "𝐬𝐜" => plusSeamCands X

set_option maxHeartbeats 8000000 in
/-- Passage from the node induction to the cup-letter statement on the actual run. -/
theorem plusWrapCrossCupLetter
    (hroot : ∀ (x : Input D) (r : Record) (root : ℕ), (H.concrete.pieces.run x).outcome = some (r, root) →
      Record.XcnAt 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 r.rootNode 0) : PlusWrapCrossCupLetter X H := by
  intro x r root h tD hΔ t ht port Yw chi d hk _hs Yn o hen j hj
  obtain ⟨-, -, -, -, hinv, -, -, hr, -, -⟩ := H.concrete.pieces.outcome_spec h
  have hsh := H.concrete.pieces.outcome_tgtShape h
  have hcw := c1_cupWords H h
  have hw := c1_wrapNode_root H h
  have hne : Yw ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨hword, -⟩ := plusWrap_keyWord X H h ht hk hne hen
  have hv := (c1HidTurns_root_facts X H h tD hΔ).1
  have hΔ' : Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 𝐊 r r.rootNode = some tD.Δ := by
    rw [hr]; exact hΔ
  have hd : plusRunDisc' X H.concrete 𝐬𝐜 x = tD.Δ :=
    Option.some.inj ((plusRunDisc'_at_run X H h).symm.trans hΔ)
  have hm : (((plusRunList' X H.concrete 𝐬𝐜 x)[t]).1, ((plusRunList' X H.concrete 𝐬𝐜 x)[t]).2.1) ∈
      discPrunedFamily (plusRunLeaf X) (plusRunDisc' X H.concrete 𝐬𝐜 x) :=
    (mem_plusDiscList.mp (List.getElem_mem ht)).1
  rw [hk, hd] at hm
  have hkey : discKeyAt (Record.wrapKeys' 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 r.rootNode 0)
      ((plusRunList' X H.concrete 𝐬𝐜 x)[t]).2.1 = some (Yn, o) := by
    have e1 : (plusRunEntry' X H.concrete 𝐬𝐜 x ((plusRunList' X H.concrete 𝐬𝐜 x)[t])).1.2.2.2.2 =
        discKeyAt (plusRunWrapKeys' X H.concrete 𝐬𝐜 x) ((plusRunList' X H.concrete 𝐬𝐜 x)[t]).2.1 := rfl
    rw [e1] at hen
    simpa only [plusRunWrapKeys', h, hr] using hen
  have hal := (Record.bandRows_keyAlong 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 (routeBlocks X).wl rfl rfl hcw hsh
    hinv.backward hinv.typed hinv.exprLinear r.rootNode 0 hw).1
  have hsound := (Record.bandRows_sound 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 hcw hsh hinv.backward hinv.typed
    hinv.exprLinear r.rootNode 0 hw).1 tD.Δ hΔ'
  obtain ⟨c, hc⟩ := c1_plusAt_root H h
  have hs : (r.plusAt 𝐂 (𝐂.stdLegS r.program (Record.fwdOut 𝐂 𝐊 r) (Record.runStarts 𝐂 𝐊 r)) 𝐊
      r.rootNode).isSome := by rw [hc]; rfl
  let z : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ) := fun _ _ _ _ _ => none
  have hap := c1_root_apart_run X H h z z z hs
  exact xcn_root_letter 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 hΔ' hv (hroot x r root h) hsound hal
    (c1_hext _) hap (extMapAll_hone z z z) (plusRunLeaf X) hm hkey hword hj

end SymPlGH.Paper.Section14Record
