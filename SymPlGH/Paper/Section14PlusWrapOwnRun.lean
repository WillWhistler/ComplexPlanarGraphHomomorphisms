module

public import SymPlGH.Paper.Section14PlusWrapOwnStation
public import SymPlGH.Paper.Section14PlusC1CupOutcome
public import SymPlGH.Paper.Section14PlusC3RootDiscFacts
public import SymPlGH.Paper.Section14PlusWrapFamilyKeyWord
public import SymPlGH.Paper.Section14PlusWrapFamilyBandCrossOcc

/-! The station reached at the cup of a single band at an outcome. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames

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
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝐬𝐜" => plusSeamCands X
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐋'" x:max => plusRunList' X H.concrete 𝐬𝐜 x

set_option maxHeartbeats 5000000 in
/-- Any relation of the rows of the root disc to lifts from the right specializes at
an actual entry to the leaf and offset of its own occurrence and its station. -/
theorem plusWrapLift_station {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {t : ℕ} (ht : t < (𝐋' x).length) {Yw : List Letter}
    {d : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hk : ((𝐋' x)[t]).1 = .wrap [] Yw (.ident Yw) d) (hne : Yw ≠ [])
    {Yn : ℕ} {o : List (ℕ × ℕ) × ℕ}
    (hkey : (plusRunEntry' X H.concrete 𝐬𝐜 x ((𝐋' x)[t])).1.2.2.2.2 = some (Yn, o))
    {F : ℕ → ℕ → Equiv.Perm (ClassVariant D DL DR C) → Prop}
    (hl : BandRowLift 𝐂 r.program 𝐓𝐋𝐔 F
      ((plusRunDisc' X H.concrete 𝐬𝐜 x).term (plusKinds 𝐂 r.program))
      (Record.bandRows 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 r.rootNode 0).1 1) :
    F (Record.occOf 𝐂 𝐊 r o).leaf (Record.occOf 𝐂 𝐊 r o).off ((𝐋' x)[t]).2.2.1 := by
  obtain ⟨hcl, -, -, -, hinv, hpl, -, hroot, -, -⟩ := H.concrete.pieces.outcome_spec h
  have hsh := H.concrete.pieces.outcome_tgtShape h
  have hcw := c1_cupWords H h
  have hw := c1_wrapNode_root H h
  obtain ⟨hword, -, hpath, -⟩ := plusWrap_keyWord X H h ht hk hne hkey
  have hΔ := plusRunDisc'_at_run X H h
  obtain ⟨hpieces, hv, -, hd, -⟩ := plusRootDisc'_facts X H h hΔ
  rw [← hroot] at hΔ
  have hmem : (((𝐋' x)[t]).1, ((𝐋' x)[t]).2.1, ((𝐋' x)[t]).2.2) ∈ 𝐋' x := List.getElem_mem ht
  have hf := mem_family_of_mem_discPruned (plusRunLeaf X) _ _ (mem_plusDiscList.mp hmem).1
  rw [hk] at hf
  have he : discKeyAt (Record.wrapKeys' 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 r.rootNode 0)
      ((𝐋' x)[t]).2.1 = some (Yn, o) := by
    change discKeyAt (plusRunWrapKeys' X H.concrete 𝐬𝐜 x) ((𝐋' x)[t]).2.1 = _ at hkey
    simpa only [plusRunWrapKeys', h, hroot] using hkey
  have hal := (Record.bandRows_keyAlong 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 (routeBlocks X).wl rfl rfl hcw hsh
    hinv.backward hinv.typed hinv.exprLinear r.rootNode 0 hw).1
  have hs := BandRowLift.at_wrap hpieces hsh hΔ hal hf he hv hd hl
  have hρ := (plusKey_reached_offset X (plusRunStepLift' X H.concrete 𝐬𝐜 x) hmem).2
  simp only [plusRunStepLift', h] at hρ
  rw [hρ]
  suffices (Record.occOf 𝐂 𝐊 r o).port = 0 by
    rw [this, zero_add] at hs
    exact hs
  obtain ⟨c, hc⟩ := c1_plusAt_root H h
  have hap := c1_root_apart_run X H h extMapOne extMapOne extMapOne (by rw [hc]; rfl)
  have hi := List.length_pos_of_ne_nil hne
  obtain ⟨w, b, hcup, -⟩ := (bandLook_spec 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 hcw hsh
    hinv.backward hinv.typed hinv.exprLinear hw hΔ (c1_hext _) hap
    (extMapAll_hone extMapOne extMapOne extMapOne) hf hi).2
  rw [bandLook_of_keyAlong 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 hsh hΔ hal hf he hword hi] at hcup
  have htr := plusCatalogue_transColour X (routeBlocks X) (routeBanks X)
  have hflat := flatTops_flatD (concreteCat X) (routeBlocks X).wl (fun _ => rfl) (fun _ => rfl) r.program
  have hB := occAt_of_mem_path htr hpl.covered hcl hpl.runs hflat hpath
  exact (occAt_cup_portOccs hB (Record.bend_tagged htr hpl.covered (Or.inl rfl) hcup)).1

end SymPlGH.Paper.Section14Record
