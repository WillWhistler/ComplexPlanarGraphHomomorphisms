module

public import SymPlGH.Paper.Section14PlusC1BandWrapTl
public import SymPlGH.Paper.Section14PlusWrapOwnRows
public import SymPlGH.Paper.Section14PlusWrapFamilyKeyWord
public import SymPlGH.Paper.Section14PlusWrapRightTrans

/-!
# The letter of `D⁺` at the cup of a letter of a band is the letter of the node of its key (Lemma 14.36)

One program `wlP` prints, at the position `p` of a wrap by one band `.wrap [] Y (.ident Y) d` of the pruned family of the
disc with the seams of the root and a letter `i` of `Y`, the letter of `D⁺` of the letter `i` of the cup of the wrap
(`PlusWrapCupLetterP`), and that letter is, in the order of the occurrence `o` of the key `(Y_n, o)` of the entry of the
wrap, the letter of the node `Y_n` at `o` (`PlusWrapCupLetterOwn`): the rows of the cups of the nodes read the first
letters of the occurrences of the keys of the geometry of the discs (`Record.bandRows_keyAlong`), and at a reversed
occurrence the letter `j` of the node is the letter `|Y| - 1 - j` of the cup (`bandLook_of_keyAlong_own`).
-/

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
/-- **The letter of `D⁺` at the cup of a letter of a band, as one program** (Lemma 14.36): there is a program `wlP`
printing at the position of a wrap by one band of the family of the root with the seams and a letter of the band the
letter of the cup of the wrap in `D⁺` (`PlusWrapCupLetterP`), which is the letter of the node of the key of the entry
of the wrap at its occurrence, in the order of the occurrence (`PlusWrapCupLetterOwn`). -/
theorem plusWrapCupLetter_exists (hmc : H.concrete.pieces.MapCosts) :
    ∃ wlP : Program (Input D × (List Step × ℕ)) (ℕ × ℕ)
        (prodBitEncoding (InputBits D) (prodBitEncoding stepsBits NB)) (prodBitEncoding NB NB),
      PlusWrapCupLetterP X H wlP ∧ PlusWrapCupLetterOwn X H wlP := by
  obtain ⟨tp, hdata⟩ := cupData_outcome X H.concrete hmc
  obtain ⟨Cc, ec, hfit⟩ := bandFold_fits
    (offAtP 𝐂𝐏 𝐊𝐏 (toTokensP (keyRunLegCP (Cp := Cp) X)) (plusRecP X H.concrete) (𝐊.arity + 1) 5)
    (keyBodyAtP (keyTabInputP (plusRecP X H.concrete) (discLensP X H.concrete) (keyGapCP X H.concrete)
      (discLegsP X H.concrete) tp))
    (keyTracesAtP 𝐂𝐏 (plusRecP X H.concrete) (plusDiscWsP X H.concrete) (discLensP X H.concrete)
      (keyGapCP X H.concrete) (discLegsP X H.concrete)
      (keyTabInputP (plusRecP X H.concrete) (discLensP X H.concrete) (keyGapCP X H.concrete)
        (discLegsP X H.concrete) tp))
    (keyChoiceAtP 𝐂𝐏 (plusRecP X H.concrete) (plusDiscWsP X H.concrete) (discLensP X H.concrete)
      (discLegsP X H.concrete)
      (keyTabInputP (plusRecP X H.concrete) (discLensP X H.concrete) (keyGapCP X H.concrete)
        (discLegsP X H.concrete) tp))
    (keyRotItemsP (plusRecP X H.concrete) (discLegsP X H.concrete))
    (rotPathP 𝐂𝐏 (plusSeamCands X) datumIsWireP (discLegCP (Cp := Cp) X) (discLegCOf (Cp := Cp) X)
      (discLegCP_run X) (plusRecP X H.concrete) (discLensP X H.concrete) (keyGapCP X H.concrete)
      (discLegsP X H.concrete))
    (portLeafP (discLensP X H.concrete) (keyTabInputP (plusRecP X H.concrete) (discLensP X H.concrete)
      (keyGapCP X H.concrete) (discLegsP X H.concrete) tp))
    (cupCloseP (plusRecP X H.concrete) (discLegsP X H.concrete))
    (bandStartsP 𝐂 (plusRecP X H.concrete) 𝐂𝐏 (discLensP X H.concrete) (keyGapCP X H.concrete))
    (plusRecP X H.concrete)
  obtain ⟨wlP, hwlP⟩ : ∃ wlP : Program (Input D × (List Step × ℕ)) (ℕ × ℕ)
      (prodBitEncoding (InputBits D) (prodBitEncoding stepsBits NB)) (prodBitEncoding NB NB),
      wlP = bandTlP (plusRecP X H.concrete)
    (offAtP 𝐂𝐏 𝐊𝐏 (toTokensP (keyRunLegCP (Cp := Cp) X)) (plusRecP X H.concrete) (𝐊.arity + 1) 5)
    (keyBodyAtP (keyTabInputP (plusRecP X H.concrete) (discLensP X H.concrete) (keyGapCP X H.concrete)
      (discLegsP X H.concrete) tp))
    (keyTracesAtP 𝐂𝐏 (plusRecP X H.concrete) (plusDiscWsP X H.concrete) (discLensP X H.concrete)
      (keyGapCP X H.concrete) (discLegsP X H.concrete)
      (keyTabInputP (plusRecP X H.concrete) (discLensP X H.concrete) (keyGapCP X H.concrete)
        (discLegsP X H.concrete) tp))
    (keyChoiceAtP 𝐂𝐏 (plusRecP X H.concrete) (plusDiscWsP X H.concrete) (discLensP X H.concrete)
      (discLegsP X H.concrete)
      (keyTabInputP (plusRecP X H.concrete) (discLensP X H.concrete) (keyGapCP X H.concrete)
        (discLegsP X H.concrete) tp))
    (keyRotItemsP (plusRecP X H.concrete) (discLegsP X H.concrete))
    (rotPathP 𝐂𝐏 (plusSeamCands X) datumIsWireP (discLegCP (Cp := Cp) X) (discLegCOf (Cp := Cp) X)
      (discLegCP_run X) (plusRecP X H.concrete) (discLensP X H.concrete) (keyGapCP X H.concrete)
      (discLegsP X H.concrete))
    (portLeafP (discLensP X H.concrete) (keyTabInputP (plusRecP X H.concrete) (discLensP X H.concrete)
      (keyGapCP X H.concrete) (discLegsP X H.concrete) tp))
    (cupCloseP (plusRecP X H.concrete) (discLegsP X H.concrete))
    (bandStartsP 𝐂 (plusRecP X H.concrete) 𝐂𝐏 (discLensP X H.concrete) (keyGapCP X H.concrete)) Cc ec := ⟨_, rfl⟩
  have hrun : ∀ {x : Input D} {r : Record} {root : ℕ} (_h : (H.concrete.pieces.run x).outcome = some (r, root))
      (p : List Step) (i : ℕ),
      (∃ c ∈ (Record.bandRows 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 r.rootNode 0).1, c.1 = p ++ [Step.compL, Step.tens_r]) →
      wlP.run (x, (p, i)) = bandLook (Record.bandRows 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 r.rootNode 0).1
        (p ++ [Step.compL, Step.tens_r]) i := by
    intro x r root h p i hex
    obtain ⟨hcl, -, -, -, hinv, hp, -, hroot, hlt, -⟩ := H.concrete.pieces.outcome_spec h
    have hn := below_nodup_outcome X Cp.tagPeriod hinv hcl
    have hd := hdata x r root h
    have hsh := H.concrete.pieces.outcome_tgtShape h
    have hcw := c1_cupWords H h
    have hw := c1_wrapNode_root H h
    have hr := plusRecP_run X H.concrete h
    have hwsr := plusDiscWsP_run X H.concrete h
    have hl : (discLensP X H.concrete).run x = wordLens (𝐂.plusProgram r.program) := by
      rw [Program.comp_run, hwsr, wordLensProgram_run]
    have hL : (discLegsP X H.concrete).run x = legsFrom 𝐊 r.program [] r.exprs := by
      rw [Program.comp_run, hr]
      exact H.concrete.fullLegsP_outcome hmc h
    have hgap := gapPlanP_run 𝐂𝐏 (plusRecP X H.concrete) (discLegsP X H.concrete) (discLensP X H.concrete) x 𝐊
      (by rw [hL, hr]) (by rw [hl, hr])
    subst hr
    have hband : ∀ j, j < ((plusRecP X H.concrete).run x).exprs.length →
        keyMark ((plusRecP X H.concrete).run x) j = true →
        BandData 𝐂 𝐊 (Record.discLeg 𝐂 𝐊 ((plusRecP X H.concrete).run x)) 𝐬𝐜 (plusRecP X H.concrete)
          (offAtP 𝐂𝐏 𝐊𝐏 (toTokensP (keyRunLegCP (Cp := Cp) X)) (plusRecP X H.concrete) (𝐊.arity + 1) 5)
          (keyBodyAtP (keyTabInputP (plusRecP X H.concrete) (discLensP X H.concrete) (keyGapCP X H.concrete)
            (discLegsP X H.concrete) tp))
          (keyTracesAtP 𝐂𝐏 (plusRecP X H.concrete) (plusDiscWsP X H.concrete) (discLensP X H.concrete)
            (keyGapCP X H.concrete) (discLegsP X H.concrete)
            (keyTabInputP (plusRecP X H.concrete) (discLensP X H.concrete) (keyGapCP X H.concrete)
              (discLegsP X H.concrete) tp))
          (keyChoiceAtP 𝐂𝐏 (plusRecP X H.concrete) (plusDiscWsP X H.concrete) (discLensP X H.concrete)
            (discLegsP X H.concrete)
            (keyTabInputP (plusRecP X H.concrete) (discLensP X H.concrete) (keyGapCP X H.concrete)
              (discLegsP X H.concrete) tp))
          (keyRotItemsP (plusRecP X H.concrete) (discLegsP X H.concrete))
          (rotPathP 𝐂𝐏 (plusSeamCands X) datumIsWireP (discLegCP (Cp := Cp) X) (discLegCOf (Cp := Cp) X)
            (discLegCP_run X) (plusRecP X H.concrete) (discLensP X H.concrete) (keyGapCP X H.concrete)
            (discLegsP X H.concrete))
          (portLeafP (discLensP X H.concrete) (keyTabInputP (plusRecP X H.concrete) (discLensP X H.concrete)
            (keyGapCP X H.concrete) (discLegsP X H.concrete) tp))
          (placePortP 𝐂𝐏 (plusRecP X H.concrete) (discLensP X H.concrete) (discLegsP X H.concrete)
            (keyTabInputP (plusRecP X H.concrete) (discLensP X H.concrete) (keyGapCP X H.concrete)
              (discLegsP X H.concrete) tp))
          (cupLenP 𝐂𝐏 (plusRecP X H.concrete) (discLensP X H.concrete))
          (cupCloseP (plusRecP X H.concrete) (discLegsP X H.concrete))
          (bandStartsP 𝐂 (plusRecP X H.concrete) 𝐂𝐏 (discLensP X H.concrete) (keyGapCP X H.concrete)) j x
          (((plusRecP X H.concrete).run x).exprs.getD j (.cup 0)) := by
      intro j hj hm
      refine ⟨hd j hj hm, fun p' a n hE => ?_⟩
      have hE' : ((plusRecP X H.concrete).run x).exprs[j]? = some (.placeCup p' a n) := by
        rw [← hE, List.getD_eq_getElem _ _ hj]; exact List.getElem?_eq_getElem hj
      exact bandStartsP_run 𝐂 𝐊 (plusRecP X H.concrete) 𝐂𝐏 (discLensP X H.concrete) (keyGapCP X H.concrete) x hl hgap hE'
    have hrun := bandTlP_run 𝐂 𝐊 (Record.discLeg 𝐂 𝐊 ((plusRecP X H.concrete).run x)) 𝐬𝐜 (plusRecP X H.concrete)
      _ _ _ _ _ _ _ (placePortP 𝐂𝐏 (plusRecP X H.concrete) (discLensP X H.concrete) (discLegsP X H.concrete)
        (keyTabInputP (plusRecP X H.concrete) (discLensP X H.concrete) (keyGapCP X H.concrete)
          (discLegsP X H.concrete) tp)) (cupLenP 𝐂𝐏 (plusRecP X H.concrete) (discLensP X H.concrete)) _ _
      x p i Cc ec hinv hsh hcw hinv.backward hinv.typed hinv.exprLinear hband hlt hw (hfit 𝐊 x hinv hn)

    rw [hwlP, hrun, bandLookK_enc _ _ _ hex]
  refine ⟨wlP, ?_, ?_⟩
  · intro x r root h tD hΔ rotateM closeM detachedM Xs da p hkey hold i hi
    obtain ⟨hcl, -, -, -, hinv, hp, -, hroot, hlt, -⟩ := H.concrete.pieces.outcome_spec h
    have hn := below_nodup_outcome X Cp.tagPeriod hinv hcl
    have hd := hdata x r root h
    have hsh := H.concrete.pieces.outcome_tgtShape h
    have hcw := c1_cupWords H h
    have hw := c1_wrapNode_root H h
    obtain ⟨hvalid, -, -⟩ := c1HidTurns_root_facts X H h tD hΔ
    have hf : (Disc.wrap [] Xs (.ident Xs) da, p) ∈ tD.Δ.family :=
      mem_family_of_mem_discPruned (plusRunLeaf X) tD.Δ _ hkey
    have hsubp := (Disc.family_sub _ _ hvalid _ hf).1
    have hΔ' : (Record.partsAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 𝐊 r r.rootNode).disc = some tD.Δ := by
      rw [hroot]; exact hΔ
    obtain ⟨c, hc⟩ := c1_plusAt_root H h
    have hs : (r.plusAt 𝐂 (𝐂.stdLegS r.program (Record.fwdOut 𝐂 𝐊 r) (Record.runStarts 𝐂 𝐊 r)) 𝐊
        r.rootNode).isSome := by rw [hc]; rfl
    have hap := c1_root_apart_run X H h rotateM closeM detachedM hs
    have hspec := bandLook_spec 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 hcw hsh hinv.backward hinv.typed hinv.exprLinear hw hΔ'
      (c1_hext _) hap (extMapAll_hone rotateM closeM detachedM) hf hi
    obtain ⟨c0, hc0, hc0Q⟩ := (Record.bandRows_complete 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 hsh r.rootNode 0).1 tD.Δ hΔ'
      _ _ (BCup.of_family tD.Δ hf)

    rw [hrun h p i ⟨c0, hc0, hc0Q⟩]
    obtain ⟨hlm, hT⟩ := hspec
    refine ⟨?_, hT⟩
    rw [hlm, compressedBase_band 𝐂 _ hsubp]
  · intro x r root h t ht Yw d hk Yn o hen j hj
    obtain ⟨hcl, -, -, -, hinv, -, -, hroot, -, -⟩ := H.concrete.pieces.outcome_spec h
    have hsh := H.concrete.pieces.outcome_tgtShape h
    have hcw := c1_cupWords H h
    have hw := c1_wrapNode_root H h
    have hne : Yw ≠ [] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨hword, -⟩ := plusWrap_keyWord X H h ht hk hne hen
    have hΔ := plusRunDisc'_at_run X H h
    rw [← hroot] at hΔ
    have hm : (((plusRunList' X H.concrete 𝐬𝐜 x)[t]).1, ((plusRunList' X H.concrete 𝐬𝐜 x)[t]).2.1) ∈
        discPrunedFamily (plusRunLeaf X) (plusRunDisc' X H.concrete 𝐬𝐜 x) :=
      (mem_plusDiscList.mp (List.getElem_mem ht)).1
    have hf := mem_family_of_mem_discPruned (plusRunLeaf X) _ _ hm
    rw [hk] at hf
    have hkey : discKeyAt (Record.wrapKeys' 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 r.rootNode 0)
        ((plusRunList' X H.concrete 𝐬𝐜 x)[t]).2.1 = some (Yn, o) := by
      have e1 : (plusRunEntry' X H.concrete 𝐬𝐜 x ((plusRunList' X H.concrete 𝐬𝐜 x)[t])).1.2.2.2.2 =
          discKeyAt (plusRunWrapKeys' X H.concrete 𝐬𝐜 x) ((plusRunList' X H.concrete 𝐬𝐜 x)[t]).2.1 := rfl
      rw [e1] at hen
      simpa only [plusRunWrapKeys', h, hroot] using hen
    have hal := (Record.bandRows_keyAlong 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 (routeBlocks X).wl rfl rfl hcw hsh
      hinv.backward hinv.typed hinv.exprLinear r.rootNode 0 hw).1
    obtain ⟨c0, hc0, hc0Q⟩ := (Record.bandRows_complete 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 hsh r.rootNode 0).1 _ hΔ
      _ _ (BCup.of_family _ hf)
    rw [hrun h _ _ ⟨c0, hc0, hc0Q⟩]
    exact bandLook_of_keyAlong_own 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 hsh hΔ hal hf hkey hword hj

end SymPlGH.Paper.Section14Record
