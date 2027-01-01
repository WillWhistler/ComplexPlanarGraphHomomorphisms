module

public import SymPlGH.Paper.Section14PlusC1BandTl
public import SymPlGH.Paper.Section14PlusDiscFamilyRowRoot

/-!
# The letter of `T` at a letter of the cup of a wrap by one band, at the outcome of the run (Lemma 14.36)

At every outcome of the run, for a wrap by one band `.wrap [] Xs (.ident Xs) da` of the pruned family of the disc with
the seams of the root at the position `p` and a letter `i` of `Xs`, the letter printed by `bandTlP` at `(p, i)` is taken
by the letter map of `D⁺` to the letter `1 + 2 i` after the leaf of the wrap in the written-out disc of the root (the
letter `2 i` of the cup of the wrap), and it is a letter of a cup of `T` at a node of the program with the letter `i` of
`Xs` there (`bandTl_exists`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The leaf of the cup of a wrap by one band** is the leaf after the one of the wrap in the written-out term. -/
theorem compressedBase_band {t : Term Letter (Piece P)} {p : List Step} {Y : Word} {d : Disc Letter (Piece P)}
    (h : t.sub p = some ((Disc.wrap [] Y (.ident Y) d).term (plusKinds Cat ws))) :
    compressedBase (flatten Cat ws t) (p ++ [Step.compL, Step.tens_r]) 0 = compressedBase (flatten Cat ws t) p 0 + 1 := by
  rw [compressedBase_append_of _ _ _ _ _ (compressedSub_flatten h)]
  simp [Disc.term, flatten, compressedBase, leafCount, PlusCatalogue.idPorts, leafPorts]

end SymPlGH.Paper.Section14Composite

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

set_option maxHeartbeats 4000000 in
/-- **The letter of `T` at a letter of the cup of a wrap by one band of the family of the root with the seams, as a
program on the inputs** (Lemma 14.36): at every outcome of the run, for a wrap by one band `.wrap [] Xs (.ident Xs) da`
at the position `p` of the pruned family of the disc with the seams of the root and a letter `i` of `Xs`, the letter
printed at `(p, i)` is taken by the letter map of `D⁺` to the letter `1 + 2 i` after the leaf of the wrap in the
written-out disc of the root, and it is a letter of a cup of `T` at a node of the program with the letter `i` of `Xs`
there. -/
theorem bandTl_exists (hmc : H.concrete.pieces.MapCosts) :
    ∃ wlP : Program (Input D × (List Step × ℕ)) (ℕ × ℕ)
        (prodBitEncoding (InputBits D) (prodBitEncoding stepsBits NB)) (prodBitEncoding NB NB),
      ∀ {x : Input D} {r : Record} {root : ℕ} (_h : (H.concrete.pieces.run x).outcome = some (r, root))
        (tD : PlusDiscText X Cp r) (_hΔ : tD.IsRoot' 𝐬𝐜 root)
        (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
        {Xs : Word} {da : Disc Letter (Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))} {p : List Step}
        (_hkey : (Disc.wrap [] Xs (.ident Xs) da, p) ∈ discPrunedFamily (plusRunLeaf X) tD.Δ)
        (_hold : ∀ a ∈ Xs, a.1 ∈ 𝐂.oldNames) {i : ℕ} (_hi : i < Xs.length),
        Record.letterMapD' 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 (Record.c1Ext 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜)
            (extMapAll rotateM closeM detachedM) (flatten 𝐂 r.program (Disc.term (plusKinds 𝐂 r.program) tD.Δ))
            (wlP.run (x, (p, i))) =
          (compressedBase (flatten 𝐂 r.program (Disc.term (plusKinds 𝐂 r.program) tD.Δ)) p 0 + 1 + 2 * i, 0) ∧
        ∃ w bb, ((wlP.run (x, (p, i))).1, CExpr.cup (w, bb)) ∈ leavesFrom (runText X Cp r) 0 ∧
          w < 𝐂.n0 r.program ∧ (portWordAt (runWs X Cp r) (w, bb))[(wlP.run (x, (p, i))).2]? = some Xs[i] := by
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
  refine ⟨bandTlP (plusRecP X H.concrete)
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
    (bandStartsP 𝐂 (plusRecP X H.concrete) 𝐂𝐏 (discLensP X H.concrete) (keyGapCP X H.concrete)) Cc ec, ?_⟩
  intro x r root h tD hΔ rotateM closeM detachedM Xs da p hkey hold i hi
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
  rw [hrun, bandLookK_enc _ _ _ ⟨c0, hc0, hc0Q⟩]
  obtain ⟨hlm, hT⟩ := hspec
  refine ⟨?_, hT⟩
  rw [hlm, compressedBase_band 𝐂 _ hsubp]

end SymPlGH.Paper.Section14Record
