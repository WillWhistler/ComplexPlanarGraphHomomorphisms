module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintAddedHole
public import SymPlGH.Paper.Section14RecordPlusEntryKitForcedAdded
public import SymPlGH.Paper.Section14RecordPlusEntryAddedRanksKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintGoodHole
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintGoodTree
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintAddedStart
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandReadoutMatchKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingSitesAdded
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandTopCLKitTree

/-!
# Chains inside a hole holding a detached node from corresponding starts, at the kit (Section 14.10,
Lemma 14.47; proof of Lemma 14.37)

At the kit of the route, `kit_hseg_detached` with corresponding starts of the readers and of the legs read backwards
(`addedStartCorr`): every reader of the tree is the reader of an output of a listed readout on its frontier, whose
private copy is read by the decoder of the readout (`readout_holeColour_len`, the island sources), and the leg of the
rank of an added private variable is the output of the listed readout whose decoder reads the variable
(`kit_hsegS_detached`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.Section14RecordKit
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
local notation "𝕋" => routeTable X (routeTyping X)
set_option hygiene false in
local notation "𝐁" => routeBlocks X
set_option hygiene false in
local notation "𝐕" => routeBanks X
set_option hygiene false in
local notation "𝐱" => kitExtra X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐂" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)

variable {RT : RecordDatum 𝐐.L} {H : Type} [Group H] (TL : LiftedLetters RT 𝐐.R.letters H) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (X' : CompressedExpansion 𝐐.R.signature)
  (hlo : X'.letterOf = 𝐐.X.letterOf) (c₁ : Fin d) (hc₁ : Expr.decodePerm code c₁ = some 1)
  (hact1 : ∀ g, act 1 g = g) (hactOne : ∀ t, act t 1 = 1) (hactMul : ∀ t g h, act t (g * h) = act t g * act t h)
  (hactComp : ∀ s t g, act (s * t) g = act s (act t g))
  (hσ : ∀ s c, TL.σ (𝐐.X.letterOf ((𝐂).colourLetter s c)) = 1)

include hlo hc₁ hact1 hactOne hactMul hactComp hσ in
set_option maxHeartbeats 8000000 in
/-- **Chains inside a hole holding a detached node from a letter of the hole to a boundary letter are chains with
share steps of the second filling from a corresponding start of the readers and of the legs read backwards** at the
kit (Lemma 14.47; the hypothesis `hsegS` of `letterChain_splice_start` at the hole), when the private sources
of the hole stand in `srcs`, separately, the leg of the rank of an added private variable of the hole has the reader of
its augmented source at its leaf, and distinct added private variables have distinct legs. -/
theorem kit_hsegS_detached (K : RecordKit) (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
    (r : Record) (hb : Backward r.program) (more : WordProgram)
    (hmore : Record.evalProgram (𝐂) 𝐄 K r = (𝐂).plusProgram r.program ++ more)
    {i : ℕ} {t : RTree} {w : ℕ}
    (hi : r.exprs.getD i (.cup 0) = .detached t w) (hcov : (𝐂).NodeCovered r.program K (.detached t w))
    {dP dE : CExpr 𝐐.R.signature}
    (hdP : (𝐂).nodePlus r.program ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r)) K
      (r.exprLegs K) (fun _ => none) i (.detached t w) = some dP)
    (hdE : evalIsland (𝐂) 𝐄 K ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r)) r i t w =
      some dE)
    (htyp : LetTyped 𝐐.X ((𝐂).plusProgram r.program) dP)
    {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = 𝐐.R.readerCount a}
    {couponOutL : H → Fin 𝐐.R.signature.coupons → RT.Perms → TSel 𝐐.R.readerCount → TSel 𝐐.R.readerCount}
    {carries : Fin 𝐐.R.signature.coupons → Bool}
    {letterCup : ∀ a : Letter, OExpr 𝐐.R.signature [] [𝐐.X.letterOf a, 𝐐.X.letterOf (dualLetter a)]}
    {letterCup' : ∀ a : Letter, OExpr 𝐐.R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
    {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel 𝐐.R.readerCount → TSel 𝐐.R.readerCount}
    {y y' tt tt' : List (Fin d)} {passes' : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop}
    {sm : Fin 𝐐.R.letters → Bool} {tabTurns' : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
    {Kc : SiteCtx 𝐐.R.signature} {σ : TSel 𝐐.R.readerCount}
    (hM : CtxMatch TL hreaders code act couponOutL carries 𝐐.X X' ((𝐂).plusProgram r.program)
      (Record.evalProgram (𝐂) 𝐄 K r) letterCup letterCup' tabF tabF' y y' tt tt' Kc 0 0 0 0 1 σ)
    {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ}
    (hH : CtxHole TL 𝐐.X ((𝐂).plusProgram r.program) Kc 0 0 1 0 0 dP dE vbE vbE' ρE oE oE')
    (hyl : vbE + nVars dP ≤ y.length) (hyl' : vbE' + nVars dE ≤ y'.length)
    (hok : ForcedOK (islandSitesB (kitForced X 𝐁 𝐕) c₁ dP dE).2 ((y.drop vbE).take (nVars dP)))
    (hsrc : SrcMatch (islandSitesB (kitForced X 𝐁 𝐕) c₁ dP dE).1 ((y.drop vbE).take (nVars dP))
      ((y'.drop vbE').take (nVars dE)))
    (stripL : ℕ → Bool) (hSl : ∀ s, stripL (𝐄.labSl s) = true) (hDp : ∀ s, stripL (𝐄.labDp s) = false)
    (hDl : ∀ s, stripL (𝐄.labDl s) = false) (hCl : ∀ s b, stripL (𝐄.labCl s b) = false)
    (hCu : ∀ s, stripL (𝐄.labCu s) = false)
    (htypE : LetTyped X' (Record.evalProgram (𝐂) 𝐄 K r) dE)
    (hstripT : ∀ (p l : ℕ) (s₁ t₁ : ℕ × Bool), (p, CExpr.table l s₁ t₁) ∈ leavesFrom Kc.fillR 0 → stripL l = true →
      tabTurns' l s₁ t₁ = privStripTurns (Record.evalProgram (𝐂) 𝐄 K r) s₁ t₁ ∧
      ∀ q (hq : q < (portWordAt (Record.evalProgram (𝐂) 𝐄 K r) t₁).length),
        (q < ((portWordAt (Record.evalProgram (𝐂) 𝐄 K r) t₁).length -
            (portWordAt (Record.evalProgram (𝐂) 𝐄 K r) s₁).length) / 2 ∨
          ((portWordAt (Record.evalProgram (𝐂) 𝐄 K r) t₁).length -
            (portWordAt (Record.evalProgram (𝐂) 𝐄 K r) s₁).length) / 2 +
              (portWordAt (Record.evalProgram (𝐂) 𝐄 K r) s₁).length ≤ q) →
        sm (X'.letterOf ((portWordAt (Record.evalProgram (𝐂) 𝐄 K r) t₁)[q]'hq)) = false)
    (srcs : List (Option ℕ)) (bwd : ℕ → ℕ × ℕ) (rk : ℕ → ℕ) (hbwd : ∀ k, (bwd k).2 = 0)
    (hSrc : ∀ (jl : ℕ) (o : Option ℕ), (islandSitesB (kitForced X 𝐁 𝐕) c₁ dP dE).1[jl]? = some o →
      srcs[vbE' + jl]? = some (o.map (· + vbE)))
    (hSep : ∀ (i₁ i₂ v : ℕ), srcs[i₁]? = some (some v) → srcs[i₂]? = some (some v) → i₁ = i₂)
    (hBwd : ∀ j, srcs[j]? = some none → (∃ z, (z, j) ∈ varLetters Kc.fillR 0 0) → oE ≤ (bwd (rk j)).1 →
      (bwd (rk j)).1 < oE + leafCount dP → vbE' ≤ j ∧ j < vbE' + nVars dE ∧
      ∃ (cA : CExpr 𝐐.R.signature) (vbA q : ℕ), LegRel LegUp dP cA ∧
        ((wrapUnits cA).map WrapUnit.nVars).sum = nVars cA ∧
        (islandSitesB (kitForced X 𝐁 𝐕) c₁ cA dE).1.length = nVars dE ∧
        (islandSitesB (kitForced X 𝐁 𝐕) c₁ cA dE).1[j - vbE']? = some (some q) ∧
        (((bwd (rk j)).1, 1), vbA + q) ∈ varLetters cA vbA oE)
    (hInj : ∀ j j', srcs[j]? = some none → srcs[j']? = some none → (∃ z, (z, j) ∈ varLetters Kc.fillR 0 0) →
      (∃ z, (z, j') ∈ varLetters Kc.fillR 0 0) → bwd (rk j) = bwd (rk j') → j = j')
    (leafL : ℕ → Bool) (hDlL : ∀ s', leafL (𝐄.labDl s') = true)
    (hleafT : ∀ (p l : ℕ) (s₁ t₁ : ℕ × Bool) (j : ℕ), (p, CExpr.table l s₁ t₁) ∈ leavesFrom Kc.fillR 0 →
      leafL l = true → j < (portWordAt (Record.evalProgram (𝐂) 𝐄 K r) t₁).length →
      passes' l s₁ t₁ j ∧ tableCont (Record.evalProgram (𝐂) 𝐄 K r) s₁
        (portWordAt (Record.evalProgram (𝐂) 𝐄 K r) s₁).length j = 1 + j) :
    ∀ (u : ℕ × ℕ) (bv : Bool) (jv : ℕ) (v v' : ℕ × ℕ) (st : List (FlowStep × Bool)),
      oE ≤ u.1 → u.1 < oE + leafCount dP →
      holeBnd ((𝐂).plusProgram r.program) dP oE bv jv = some v →
      holeBnd (Record.evalProgram (𝐂) 𝐄 K r) dE oE' bv jv = some v' →
      LetterChainIn (ws := (𝐂).plusProgram r.program) (passes := plusPasses ((𝐂).plusProgram r.program))
        (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount dP) Kc.fillL u st v →
      ∃ u' s', addedStartCorr Kc srcs bwd rk u u' ∧
        LetterChainS sm X' (Record.evalProgram (𝐂) 𝐄 K r) letterCup' passes' tabTurns' Kc.fillR u' s' v' ∧
        (holeCorr TL code act X' (Record.evalProgram (𝐂) 𝐄 K r) ρE dE vbE' y' bv jv)⁻¹ *
          chainTransportS TL code act (inPC TL X' (Record.evalProgram (𝐂) 𝐄 K r))
            (outPC TL X' (Record.evalProgram (𝐂) 𝐄 K r)) X' (Record.evalProgram (𝐂) 𝐄 K r) 1 Kc.fillR y' s' =
        (holeCorr TL code act 𝐐.X ((𝐂).plusProgram r.program) ρE dP vbE y bv jv)⁻¹ *
          chainTransport TL code act (inPC TL 𝐐.X ((𝐂).plusProgram r.program))
            (outPC TL 𝐐.X ((𝐂).plusProgram r.program)) 𝐐.X ((𝐂).plusProgram r.program) 1 Kc.fillL y st := by
  set lg := (𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r) with hlg
  have hpiece : ∀ i j o a, legPiece (lg i j o a) = true := fun i j o a =>
    legPiece_stdLegS (𝐂) r.program _ _ i j o a
  have hcov₀ := hcov
  obtain ⟨m, hm, hinc, -, -, htree⟩ := hcov
  obtain ⟨b, mb⟩ := m
  have hmb : mb = false := hK t r.program w (b, mb) hm
  subst hmb
  set s := (𝐂).side (b, false) with hs
  obtain ⟨kincl, hk⟩ := Option.isSome_iff_exists.mp hinc
  have hbank : b ∈ 𝐕.banks s := by
    by_contra hb'
    have h0 : (if b ∈ 𝐕.banks s then keyAt X (routeTyping X) 𝐱 (closureKey X 𝐁 𝐕 s b false)
        (flatLetter 𝐁.wl (b, false)) [colourAt X (routeTyping X) s true, kitColour X s] else none) = some kincl := hk
    rw [if_neg hb'] at h0
    cases h0
  have hwl : (𝐂).wl (b, false) = [((routeExtraction X).vacLetter (𝐕.vacOf b), true)] := 𝐕.bankWord s b hbank
  set x := ((routeExtraction X).vacLetter (𝐕.vacOf b), true) with hx
  -- the public node
  have hc₀ := hdP
  simp only [PlusCatalogue.nodePlus, hm, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    PlusCatalogue.occAt] at hdP
  obtain ⟨incl, ⟨kk, hkk, rfl⟩, one, hone', tm, htm, two, htwo', l, hl, rfl⟩ := hdP
  rw [← hs, hk] at hkk
  cases hkk
  have hfk : kitForced X 𝐁 𝐕 kincl = true := kitForced_inclusion X 𝐁 𝐕 s b hk
  -- the private node
  have hdet : evalDetached (𝐂) 𝐄 K r.program t w = some (s, b, (𝐂).detachedP r.program t) := by
    simp only [evalDetached, hm]
    rfl
  have hbw : evalBankWord (𝐂) K r.program t w = (𝐂).wl (b, false) := by simp only [evalBankWord, hm]
  have hdE₀ := hdE
  unfold evalIsland at hdE
  rw [hdet, Option.bind_some] at hdE
  obtain ⟨cc, hcc, rfl⟩ := Option.map_eq_some_iff.mp hdE
  unfold islandCore at hcc
  obtain ⟨body, hbody, rfl⟩ := Option.map_eq_some_iff.mp hcc
  simp only [hbw, hwl] at hH hok hsrc hyl hyl' htypE hstripT hSrc hBwd ⊢
  rw [hwl] at htyp
  -- the ports of the island core
  set I := islandPortsAt (𝐄.leafP r.program) ((𝐂).colourLetter s false) (𝐄.decZ s) (evalBase (𝐂) 𝐄 K r i)
    ((𝐂).detachedP r.program t) ((𝐂).emptyAddr r.program, false) (𝐄.labCl s b) (𝐄.labCu s) (𝐄.labDp s)
    (𝐄.labSl s) (𝐄.labDl s) (𝐄.decs s) with hI
  have hlt : i < r.exprs.length := by
    by_contra h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hi
    cases hi
  obtain ⟨m', hm'⟩ := evalWords_prefix (𝐂) 𝐄 K r.program ((𝐂).plusProgram r.program) (r.exprs.take i)
  have good : ∀ ξ ∈ islandPortLists (𝐄.leafP r.program) ((𝐂).colourLetter s false) (𝐄.decZ s)
      ((𝐂).detachedP r.program t), ∀ e ∈ ξ.map Prod.fst, e < evalBase (𝐂) 𝐄 K r i := by
    intro ξ hξ e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    have hlt : p.1 < ((𝐂).plusProgram r.program).length := by
      rcases mem_islandPortLists (𝐂) r.program _ _ _ ξ hξ p hp with ⟨a, rfl⟩ | ⟨y, hy, he⟩
      · exact leafAddr_lt_plusProgram (𝐂) r.program a
      · rw [he]; exact (𝐂).detachedP_ports_lt r.program t y hy
    unfold evalBase
    rw [hm', List.length_append]
    omega
  have hpl := islandPlaced_evalIsland (𝐂) 𝐄 K r hlt hi hdet good ((𝐂).emptyAddr r.program, false)
    (𝐄.labCl s b) (𝐄.labCu s) (𝐄.labDp s) (𝐄.labSl s) (𝐄.labDl s) (𝐄.decs s)
  have hws₂ : ∀ p : ℕ × Bool, p.1 < ((𝐂).plusProgram r.program).length →
      portWordAt (Record.evalProgram (𝐂) 𝐄 K r) p = portWordAt ((𝐂).plusProgram r.program) p := fun p hp => by
    rw [hmore]; exact portWordAt_append_lt _ more p hp
  have hW : ∀ j < ((𝐂).plusProgram r.program).length,
      (evalWords (𝐂) 𝐄 K r.program ((𝐂).plusProgram r.program) (r.exprs.take i)).word j =
        ((𝐂).plusProgram r.program).word j := fun j hj => by
    rw [hm']; exact word_prefix _ _ _ hj
  have hAmem := leaf_colourLetter_mem (𝐂) s false
  have hVmem := leaf_colourLetter_mem (𝐂) s true
  have hct := kitCatalogue_colourLetter X 𝐁 𝐕 s true
  have hcf := kitCatalogue_colourLetter X 𝐁 𝐕 s false
  have hAbar : (((𝐂).colourLetter s false).1, !((𝐂).colourLetter s false).2) = (𝐂).colourLetter s true := by
    rw [hct, hcf]; try rfl
  have hleafW : ∀ c' : Bool, (evalWords (𝐂) 𝐄 K r.program ((𝐂).plusProgram r.program) (r.exprs.take i)).word
      ((𝐂).leafAddr r.program ((𝐂).colourLetter s c')) = [(𝐂).colourLetter s c'] := fun c' => by
    rw [hW _ (leafAddr_lt_plusProgram (𝐂) r.program _),
      (𝐂).word_leafAddr r.program _ (leaf_colourLetter_mem (𝐂) s c')]
  have hlegW : portWordAt (Record.evalProgram (𝐂) 𝐄 K r) I.leg =
      [(𝐂).colourLetter s true, (𝐂).colourLetter s true, (𝐂).colourLetter s false] := by
    show (Record.evalProgram (𝐂) 𝐄 K r).word (islandAddr (𝐄.leafP r.program) ((𝐂).colourLetter s false) (𝐄.decZ s)
      (evalBase (𝐂) 𝐄 K r i) ((𝐂).detachedP r.program t) 1) = _
    rw [word_evalProgram_island (𝐂) 𝐄 K r hlt hi hdet good 1 _ rfl]
    simp only [legPorts, SymPlGH.Record.Direct.crossWord, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      SymPlGH.Record.Direct.portWord, Bool.false_eq_true, ↓reduceIte]
    rw [show (𝐄.leafP r.program (((𝐂).colourLetter s false).1, !((𝐂).colourLetter s false).2)).1 =
        (𝐂).leafAddr r.program ((𝐂).colourLetter s true) by rw [hAbar]; rfl,
      show (𝐄.leafP r.program ((𝐂).colourLetter s false)).1 = (𝐂).leafAddr r.program ((𝐂).colourLetter s false) from rfl,
      hleafW true, hleafW false]
    rfl
  have hleg : ∀ a ∈ portWordAt (Record.evalProgram (𝐂) 𝐄 K r) I.leg, TL.σ (X'.letterOf a) = 1 := by
    intro a ha
    rw [hlegW] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rw [hlo]
    rcases ha with rfl | rfl | rfl <;> exact hσ _ _
  -- the tree and its enlarged tree
  obtain ⟨e, he, hSR⟩ := kit_sRel_tree X TL code act X' hlo c₁ hc₁ hact1 hactOne hactMul hactComp hσ K r hb
    (Record.runStarts (𝐂) K r) (startsAux_runStarts (𝐂) K r) hi hm (Record.evalProgram (𝐂) 𝐄 K r) hws₂ _ hW I
    (evalBase (𝐂) 𝐄 K r i) (𝐄.labCl s b) (𝐄.labCu s) (𝐄.labDp s) (𝐄.labSl s) rfl hleg hpl stripL (hSl s) (hDp s)
    (hDl s) htree htm
  have hTR := hSR.1
  obtain rfl : e = body := Option.some.inj (he.symm.trans hbody)
  -- the equality tensors of one and two legs
  obtain ⟨kone, hkone, rfl⟩ := hone'
  have hj' := treeMap_snd_eq_localWords (𝐂) r.program lg i s t 2 tm.1 tm.2 htm
  obtain ⟨ktwo, hktwo, rfl⟩ := htwo'
  have hone := occAt_eqOne_detached (𝐂) K r (startsAux_runStarts (𝐂) K r) hi hm
    ((𝐂).wrapOcc r.program (lg i 1) kone [] [(𝐂).colourLetter s false])
    (by simp only [PlusCatalogue.occAt, hkone, Option.map_some]; rfl)
  have htwo := occAt_eqTwo_detached (𝐂) K r (startsAux_runStarts (𝐂) K r) hi hm
    ((𝐂).wrapOcc r.program (lg i tm.2) ktwo [(𝐂).colourLetter s true, (𝐂).colourLetter s false] [])
    (by rw [← hj']; simp only [PlusCatalogue.occAt, hktwo, Option.map_some]; rfl)
  rw [hkone] at hone
  rw [hktwo] at htwo
  simp only [Option.map_some, Option.getD_some] at hone htwo
  rw [hone, htwo] at htyp ⊢
  rw [hone, htwo] at hH hok hsrc hyl hSrc hBwd
  -- the units of the rest
  obtain ⟨f, g, hfg, hf⟩ := treeMap_head (𝐂) r.program lg i s t 2 tm.1 tm.2 htm
  have h1 : wrapUnits (CExpr.comp ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) kone []
      [(𝐂).colourLetter s false]) tm.1) = wrapUnits ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) kone []
      [(𝐂).colourLetter s false]) ++ wrapUnits tm.1 := by
    rw [hfg]
    cases f with
    | occ k => exact absurd rfl (hf k)
    | _ => rfl
  set Y := (𝐂).ports r.program (dualItems l) with hY
  have hWU : wrapUnits (.comp (.tensor (.identity ((𝐂).colourPort r.program s true))
      (.tensor (.comp ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) kone [] [(𝐂).colourLetter s false]) tm.1)
        (.identity ((𝐂).colourPort r.program s false))))
      (.comp (.tensor (.identity ((𝐂).colourPort r.program s true)) ((𝐂).crossLeft r.program s false Y))
        (.tensor ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) ktwo
          [(𝐂).colourLetter s true, (𝐂).colourLetter s false] []) ((𝐂).idPorts r.program Y)))) =
      [(kone, ([] : Word).map fun _ => false, [(𝐂).colourLetter s false].map fun _ => false)] ++
        (wrapUnits tm.1 ++ [(ktwo, [(𝐂).colourLetter s true, (𝐂).colourLetter s false].map fun _ => false,
          ([] : Word).map fun _ => false)]) := by
    show [] ++ (wrapUnits (CExpr.comp _ tm.1) ++ []) ++
      (([] ++ wrapUnits ((𝐂).crossLeft r.program s false _)) ++
        (wrapUnits ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) ktwo _ []) ++ wrapUnits ((𝐂).idPorts r.program _))) = _
    rw [h1, wrapUnits_noVars _ (cexprNoVars_crossLeft (𝐂) r.program _ _ _),
      wrapUnits_noVars _ (cexprNoVars_idPorts (𝐂) r.program _), wrapUnits_wrapOcc_idLegs, wrapUnits_wrapOcc_idLegs]
    simp
  -- the rail keeps the permutation
  have hbY := kit_portOK_dualItems X 𝐁 𝐕 r.program s t l htree hl
  have holdY := kit_old_portsWord X 𝐁 𝐕 r.program Y hbY
  obtain ⟨ERL, ERR, psR, hERL, hERR, -⟩ := kit_rail_value X 𝐁 𝐕 s r.program Y hbY holdY hktwo
  have hinRL := EvenProg.inLettersC_spec 𝐐.X ((𝐂).plusProgram r.program) _ hERL
  have houtRR := outLettersC_spec 𝐐.X ((𝐂).plusProgram r.program) _ hERR
  have hPQ : outPC TL 𝐐.X ((𝐂).plusProgram r.program)
      (.tensor (.identity ((𝐂).colourPort r.program s true))
        (.tensor (.comp ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) kone [] [(𝐂).colourLetter s false]) tm.1)
          (.identity ((𝐂).colourPort r.program s false)))) =
      outPC TL 𝐐.X ((𝐂).plusProgram r.program)
        (.comp (.tensor (.identity ((𝐂).colourPort r.program s true)) ((𝐂).crossLeft r.program s false Y))
          (.tensor ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) ktwo
            [(𝐂).colourLetter s true, (𝐂).colourLetter s false] []) ((𝐂).idPorts r.program Y))) := by
    have ht := htyp.2.1.2.2
    simp only [outPC]
    rw [ht]
    show wordPerm TL.σ (inLettersC 𝐐.X ((𝐂).plusProgram r.program)
      (.tensor (.identity ((𝐂).colourPort r.program s true)) ((𝐂).crossLeft r.program s false Y))) =
      wordPerm TL.σ (outLettersC 𝐐.X ((𝐂).plusProgram r.program)
        (.tensor ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) ktwo
          [(𝐂).colourLetter s true, (𝐂).colourLetter s false] []) ((𝐂).idPorts r.program Y)))
    rw [← hinRL, ← houtRR]
    simp only [List.map_append, List.map_cons, List.map_nil, wordPerm_append, wordPerm_cons, wordPerm_nil,
      hσ, one_mul, mul_one]
  -- the root
  have hT := stdLegS_detached_colour (𝐂) K r hi hm true
  have hF := stdLegS_detached_colour (𝐂) K r hi hm false
  rw [hwl] at hT hF
  simp only [↓reduceIte, Nat.add_zero, Bool.false_eq_true, List.length_singleton] at hT hF
  have hxleg : IsBankLeg (lg i 0 0 x) := by
    have hsel : Record.fwdOut (𝐂) K r i 0 0 = false := by
      unfold Record.fwdOut
      rw [fwdNode_detached_zero r hi, Bool.false_and]
    unfold IsBankLeg
    simp only [hlg, PlusCatalogue.stdLegS, hsel, Bool.false_eq_true, ↓reduceIte, PlusCatalogue.stdLeg]
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  have hpC : outPC TL 𝐐.X ((𝐂).plusProgram r.program) (.identity ((𝐂).colourPort r.program s false)) = 1 := by
    simp only [outPC, outLettersC, PlusCatalogue.colourPort, portWordAt, Bool.false_eq_true, ↓reduceIte,
      (𝐂).word_leafAddr r.program _ hAmem, List.map_cons, List.map_nil, wordPerm_cons, wordPerm_nil, hσ, one_mul]
  have hRRTop : ∀ ρ : H, topCL code act (inPC TL 𝐐.X ((𝐂).plusProgram r.program))
      (outPC TL 𝐐.X ((𝐂).plusProgram r.program))
      (.tensor ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) ktwo
        [(𝐂).colourLetter s true, (𝐂).colourLetter s false] []) ((𝐂).idPorts r.program Y)) [c₁] ρ = 1 := by
    intro ρ'
    rw [topCL_tensor_free_right code act _ _ hactOne _ _
      (occFree_of_cexprNoVars _ (cexprNoVars_idPorts (𝐂) r.program _)), nVars_wrapOcc_idLegs]
    exact topCL_wrapOcc_idLegs (𝐂) r.program code act _ _ hactOne hc₁ ktwo _ _ _
  have hxmem : x ∈ (𝐂).letters := (𝐂).wl_listed (b, false) x (by rw [hwl]; exact List.mem_singleton_self _)
  have hxl : (𝐂).leafAddr r.program x < ((𝐂).plusProgram r.program).length := leafAddr_lt_plusProgram (𝐂) r.program x
  have hel : (𝐂).emptyAddr r.program < ((𝐂).plusProgram r.program).length := emptyAddr_lt_plusProgram (𝐂) r.program
  have hemp : portWordAt (Record.evalProgram (𝐂) 𝐄 K r) ((𝐂).emptyAddr r.program, false) = [] := by
    rw [hws₂ _ hel]; simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, (𝐂).word_emptyAddr r.program]
  -- the tuples of the tree and of the enlarged tree
  obtain ⟨yb, ytm, yb', z', hysE, hysE', hyb, hyb', hV⟩ := validT_detached_root (𝐂) r.program hact1 hactOne hc₁
    (lg i 0) (hpiece i 0) kincl hfk x
    ((𝐂).colourLetter s true) ((𝐂).colourLetter s false) hxleg ⟨_, hT⟩ ⟨_, hF⟩
    ((𝐂).colourPort r.program s true) ((𝐂).colourPort r.program s false) _ _ (kitForced_eqOne X 𝐁 𝐕 s hkone)
    (wrapUnit_idLegs_nVars (P := 𝐐) kone _ _) (kitForced_eqTwo X 𝐁 𝐕 s hktwo) (wrapUnit_idLegs_nVars (P := 𝐐) ktwo _ _)
    hWU (nVars_wrapOcc_idLegs (𝐂) r.program kone _ _)
    (fun ρ' => topCL_wrapOcc_idLegs (𝐂) r.program code act _ _ hactOne hc₁ kone _ _ ρ')
    (by simp only [cexprNoVars, cexprNoVars_crossLeft (𝐂) r.program, Bool.true_and])
    (by rw [EvenProg.nVars_tensor, nVars_wrapOcc_idLegs, nVars_of_cexprNoVars _ (cexprNoVars_idPorts (𝐂) r.program _)])
    hRRTop hpC hPQ _ _ _ _ _ _ _ hTR _ _ (length_slice y vbE _ hyl) (length_slice y' vbE' _ hyl') hok hsrc
  have hlen1 := congrArg List.length hysE
  have hlen2 := congrArg List.length hysE'
  simp only [List.length_take, List.length_drop, List.length_append, List.length_cons] at hlen1 hlen2
  have hVt := hV.1
  have hVb := hV.2.1
  have hone1 := nVars_wrapOcc_idLegs (𝐂) r.program kone [] [(𝐂).colourLetter s false]
  have hval : ValidT (kitForced X 𝐁 𝐕) c₁ tm.1 e
      ((y.drop (vbE + (nVars ((𝐂).wrapOcc r.program (lg i 0) kincl [x]
        [(𝐂).colourLetter s true, (𝐂).colourLetter s false]) +
          nVars ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) kone [] [(𝐂).colourLetter s false])))).take
        (nVars tm.1))
      ((y'.drop (vbE' + nVars ((𝐂).readsAt r.program (lg i 0) 0 [x]))).take (nVars e)) := by
    have e1 := slice_mid_strip y vbE _ (yb ++ [c₁, c₁]) ytm [c₁] (by rw [hysE]; simp) hyl
    have e2 := slice_mid_strip y' vbE' _ yb' z' [] (by rw [hysE']; simp) hyl'
    rw [hVt] at e1
    rw [hVb] at e2
    rw [show nVars ((𝐂).wrapOcc r.program (lg i 0) kincl [x] [(𝐂).colourLetter s true, (𝐂).colourLetter s false]) +
        nVars ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) kone [] [(𝐂).colourLetter s false]) =
        (yb ++ [c₁, c₁]).length by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
      ← hyb', e1, e2]
    exact hV
  -- the target of the tree is the string of the rail
  have hout : outLettersC 𝐐.X ((𝐂).plusProgram r.program) tm.1 =
      ((Y.map (portWordAt ((𝐂).plusProgram r.program))).flatten).map 𝐐.X.letterOf := by
    have ht := htyp.2.1.2.2
    rw [show inLettersC 𝐐.X ((𝐂).plusProgram r.program)
        (.comp (.tensor (.identity ((𝐂).colourPort r.program s true)) ((𝐂).crossLeft r.program s false Y))
          (.tensor ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) ktwo
            [(𝐂).colourLetter s true, (𝐂).colourLetter s false] []) ((𝐂).idPorts r.program Y))) =
        inLettersC 𝐐.X ((𝐂).plusProgram r.program)
          (.tensor (.identity ((𝐂).colourPort r.program s true)) ((𝐂).crossLeft r.program s false Y)) from rfl,
      ← hinRL] at ht
    simp only [outLettersC, PlusCatalogue.colourPort, portWordAt, Bool.false_eq_true, ↓reduceIte,
      (𝐂).word_leafAddr r.program _ (leaf_colourLetter_mem (𝐂) _ _), List.map_cons, List.map_nil,
      List.map_append] at ht
    have ht' := List.append_cancel_left ht
    exact List.append_cancel_right ht'
  have htwoL := occAt_eqTwo_lens (𝐂) r.program (fun _ _ => (𝐂).idLegs r.program) i 0 (some ktwo)
    ((𝐂).colourLetter s true) ((𝐂).colourLetter s false) rfl (fun o => by
      simp [PlusCatalogue.idLegs, inLen, portWordAt, (𝐂).word_leafAddr r.program _ (leaf_colourLetter_mem (𝐂) _ _)])
  -- the pieces of the node take their colours
  have hcolT := colourPort_length (Cat := 𝐂) (ws := r.program) ((𝐂).colourLetter_mem s true)
  have hcolF := colourPort_length (Cat := 𝐂) (ws := r.program) ((𝐂).colourLetter_mem s false)
  have hemp0 : (portWordAt ((𝐂).plusProgram r.program) ((𝐂).emptyAddr r.program, false)).length = 0 := by
    rw [portWordAt_emptyLeaf (𝐂) r.program]; try rfl
  have hidl : ∀ o a, legPiece ((𝐂).idLegs r.program o a) = true := fun o a => rfl
  have hleaf : ∀ i j o a, (∀ f g, lg i j o a ≠ .comp f g) ∧ ∀ f g, lg i j o a ≠ .tensor f g := by
    intro i j o a
    have := hpiece i j o a
    exact ⟨fun f g h => by rw [h] at this; simp [legPiece] at this,
      fun f g h => by rw [h] at this; simp [legPiece] at this⟩
  have hnocup : ∀ i j o a, ∀ w, lg i j o a ≠ .cup w := by
    intro i j o a w h
    have := hpiece i j o a
    rw [h] at this
    simp [legPiece] at this
  have hleg1 : ∀ i j o a, a ∈ (𝐂).letters → inLen ((𝐂).plusProgram r.program) (lg i j o a) = 1 := by
    intro i j o a ha
    simp only [hlg, PlusCatalogue.stdLegS, PlusCatalogue.stdLeg]
    split_ifs <;> simp [inLen, portWordAt, (𝐂).word_leafAddr r.program _ ha]
  have htreeOK := treeOK_of_covered_bw (𝐂) hb s t htree
  have hYs : CrossLeftOK (Cat := 𝐂) (ws₀ := r.program) (ws := (𝐂).plusProgram r.program) s false Y.reverse := by
    intro q hq
    have h1 := (hbY q (List.mem_reverse.mp hq)).1
    exact ⟨by simpa using catAddr_length (𝐂) r.program h1 q.2 s false true,
      by simpa using catAddr_length (𝐂) r.program h1 q.2 s false false⟩
  have htmT : ∀ o, (runTgt ((𝐂).plusProgram r.program) tm.1 o).length = portsLenW ((𝐂).plusProgram r.program) Y := by
    intro o
    rw [length_runTgt_outLettersC 𝐐.X ((𝐂).plusProgram r.program) tm.1 o, hout]
    simp [portsLenW, List.length_flatten, List.map_map, Function.comp_def]
  -- the strips of the island core share their turn coordinates
  have hlegC : (portWordAt (Record.evalProgram (𝐂) 𝐄 K r) I.leg).length =
      (SymPlGH.Record.Direct.crossWord (evalWords (𝐂) 𝐄 K r.program ((𝐂).plusProgram r.program) (r.exprs.take i)).word
        (legPorts (𝐄.leafP r.program) ((𝐂).colourLetter s false))).length := by
    show ((Record.evalProgram (𝐂) 𝐄 K r).word (islandAddr (𝐄.leafP r.program) ((𝐂).colourLetter s false) (𝐄.decZ s)
      (evalBase (𝐂) 𝐄 K r i) ((𝐂).detachedP r.program t) 1)).length = _
    rw [word_evalProgram_island (𝐂) 𝐄 K r hlt hi hdet good 1 _ rfl]
  have hplace : ∀ {k' : ℕ} {Yw : Word} {c₀ : GTree},
      StripIn (((𝐂).detachedP r.program t).toG ((𝐂).plusProgram r.program).word (𝐄.decL s) (𝐄.decZ s)) 0 k' Yw c₀ →
      (portWordAt (Record.evalProgram (𝐂) 𝐄 K r) (I.wp (k' + 2))).length =
        2 * (portWordAt (Record.evalProgram (𝐂) 𝐄 K r) (I.wp k')).length +
          (portWordAt (Record.evalProgram (𝐂) 𝐄 K r) I.leg).length := fun hSI => by
    rw [stripIn_placed ((𝐂).plusProgram r.program).word (𝐄.decL s) _ 0 hpl hSI, hlegC]
  -- the legs of one letter
  have hlegOne : ∀ i' j o a, a ∈ (𝐂).letters → PaintLegOne ((𝐂).plusProgram r.program) (lg i' j o a) := by
    intro i' j o a ha
    simp only [hlg, PlusCatalogue.stdLegS, PlusCatalogue.stdLeg]
    split_ifs
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inr ⟨_, rfl, by simp [portWordAt, (𝐂).word_leafAddr r.program _ ha]⟩)
  have hS0 := startsAux_runStarts (𝐂) K r
  have hwire : ∀ k, (𝐂).wl ((𝐂).readoutWire s k) ≠ [(𝐂).colourLetter s false, (𝐂).colourLetter s false] :=
    fun k => plusCatalogue_readoutWire_ne_colours X 𝐁 𝐕 s k
  -- the colour legs of the local tensors of the tree read nothing
  have hcolLeg : ∀ (jj : ℕ) (u v : Word), (jj, u, v) ∈ (RTree.localWords (𝐂) s t 2).1 → ∀ o,
      (u ++ v)[o]? = some ((𝐂).colourLetter s false) → (Record.fwdOut (𝐂) K r i jj o = false) →
      (Record.bwdOut (𝐂) K r i jj o = false) →
      lg i jj o ((𝐂).colourLetter s false) = .identity ((𝐂).leafAddr r.program ((𝐂).colourLetter s false), false) := by
    intro jj u v hmem o ho h1 h2
    exact stdLegS_colour_of_legWords (𝐂) K r hS0 (legWords_of_mem_localWords (𝐂) K r hi hm hmem) ho h1 h2
  have hTU : ∀ q ∈ unitsPos tm.1 (vbE + (nVars ((𝐂).wrapOcc r.program (lg i 0) kincl [x]
        [(𝐂).colourLetter s true, (𝐂).colourLetter s false]) +
        nVars ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) kone [] [(𝐂).colourLetter s false])))
        (oE + leafCount ((𝐂).wrapOcc r.program (lg i 0) kincl [x] [(𝐂).colourLetter s true, (𝐂).colourLetter s false]) +
          1 + leafCount ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) kone [] [(𝐂).colourLetter s false])),
      (kitForced X 𝐁 𝐕 q.2.2.1 = true ∧ (∀ b ∈ q.2.2.2.1, b = false) ∧ ∀ b ∈ q.2.2.2.2, b = false) ∨
      (kitForced X 𝐁 𝐕 q.2.2.1 = false ∧ q.2.2.2.1 = [false] ∧
        ∃ (R : CExpr 𝐐.R.signature) (oR iR vbR : ℕ) (ρR : H) (pR : ℕ),
        TgtIn ((𝐂).plusProgram r.program) (outPC TL 𝐐.X ((𝐂).plusProgram r.program)) tm.1 ρE R oR iR vbR ρR pR ∧
        IsRU (kitForced X 𝐁 𝐕) R q.2.2 ∧
        q.1 = oE + leafCount ((𝐂).wrapOcc r.program (lg i 0) kincl [x]
          [(𝐂).colourLetter s true, (𝐂).colourLetter s false]) + 1 +
          leafCount ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) kone [] [(𝐂).colourLetter s false]) + oR ∧
        q.2.1 = vbE + (nVars ((𝐂).wrapOcc r.program (lg i 0) kincl [x]
          [(𝐂).colourLetter s true, (𝐂).colourLetter s false]) +
          nVars ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) kone [] [(𝐂).colourLetter s false])) + vbR ∧
        ∀ o', o' < q.2.2.2.2.length →
          ((runTgt ((𝐂).plusProgram r.program) R (oE + leafCount ((𝐂).wrapOcc r.program (lg i 0) kincl [x]
            [(𝐂).colourLetter s true, (𝐂).colourLetter s false]) + 1 +
            leafCount ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) kone [] [(𝐂).colourLetter s false]) + oR))[o']?).map
              Prod.fst =
          some (q.1 + 3 + o', if q.2.2.2.2.getD o' false then 1 else 0)) := by
    intro q hq
    rcases unitsPos_treeMap (𝐂) r.program ((𝐂).plusProgram r.program) (outPC TL 𝐐.X ((𝐂).plusProgram r.program)) lg i s
        (kitForced X 𝐁 𝐕) (fun j o a => hpiece i j o a) (kit_readout_not_forced X 𝐁 𝐕 s)
        (fun kd h => kitForced_eqDup X 𝐁 𝐕 s h) t 2 tm.1 tm.2 htm ρE _ _ q hq with
      ⟨hf, jj, hmem, h3⟩ | ⟨hf, jj, k, kk, oR, iR, vbR, ρR, pR, hk, hmem, hT, h1, h2, h3⟩
    · left
      have hfn := fwdNode_eqDup_detached (Cat := 𝐂) (r := r) hi (m := (b, false)) hwire hmem
      have hid : ∀ o, o < 3 → lg i jj o ((𝐂).colourLetter s false) =
          .identity ((𝐂).leafAddr r.program ((𝐂).colourLetter s false), false) := by
        intro o ho
        refine hcolLeg jj _ _ hmem o ?_ (by simp [Record.fwdOut, hfn]) (by simp [Record.bwdOut, hfn])
        interval_cases o <;> rfl
      refine ⟨hf, ?_, ?_⟩ <;> rw [h3] <;>
        simp [PlusCatalogue.readsAt, chainFlags, hid 0 (by omega), hid 1 (by omega), hid 2 (by omega), isReadLeg]
    · right
      have hw := legWords_of_mem_localWords (𝐂) K r hi hm hmem
      have hid0 : lg i jj 0 ((𝐂).colourLetter s false) =
          .identity ((𝐂).leafAddr r.program ((𝐂).colourLetter s false), false) := by
        refine hcolLeg jj _ _ hmem 0 rfl ?_ ?_
        · simp only [Record.fwdOut, hw, fwdOutLeg]; simp
        · simp only [Record.bwdOut, hw]; simp
      refine ⟨hf, by rw [h3]; simp [PlusCatalogue.readsAt, chainFlags, hid0, isReadLeg], _, oR, iR, vbR, ρR, pR, hT,
        ⟨_, kk, _, rfl, isLegChain_readsAt (𝐂) r.program _ (fun o a => hpiece i jj o a) 0 _,
          isLegChain_readsAt (𝐂) r.program _ (fun o a => hpiece i jj o a) _ _, by rw [h3] at hf; exact hf, h3⟩, h1, h2, ?_⟩
      intro o' ho'
      rw [h3] at ho' ⊢
      simp only [length_chainFlags_readsAt] at ho'
      obtain ⟨a, ha⟩ : ∃ a, ((𝐂).wl ((𝐂).readoutWire s k))[o']? = some a := ⟨_, List.getElem?_eq_getElem ho'⟩
      have key : ∀ O, ((runTgt ((𝐂).plusProgram r.program) ((𝐂).wrapOcc r.program (lg i jj) kk
          [(𝐂).colourLetter s false] ((𝐂).wl ((𝐂).readoutWire s k))) O)[o']?).map Prod.fst =
          some (O + 3 + o', if (chainFlags ((𝐂).readsAt r.program (lg i jj) 1
            ((𝐂).wl ((𝐂).readoutWire s k)))).getD o' false then 1 else 0) := by
        intro O
        simp only [PlusCatalogue.wrapOcc, runTgt, List.length_singleton]
        rw [runTgt_readsAt_get (𝐂) r.program ((𝐂).plusProgram r.program) (lg i jj) _ 1 _ o' a
          (fun o'' c hc => hlegOne i jj o'' c ((𝐂).wl_listed _ c hc)) ha,
          chainFlags_readsAt_get (𝐂) r.program (lg i jj) _ 1 o' a ha]
        have hl0 : leafCount ((𝐂).readsAt r.program (lg i jj) 0 [(𝐂).colourLetter s false]) = 2 := by
          simp only [PlusCatalogue.readsAt, leafCount]
          rw [show leafCount (lg i jj 0 ((𝐂).colourLetter s false)) = 1 by rw [hid0]; rfl]
        simp only [leafCount, hl0, Option.some.injEq, Prod.mk.injEq, and_true]
        try omega
      rw [key, h1]
      try simp only [Option.some.injEq, Prod.mk.injEq, and_true]
      try omega
  -- the tree and the enlarged tree with their readouts matched
  obtain ⟨e₁, he₁, hRM⟩ := kit_readMatch_tree X TL code act X' hlo c₁ hc₁ hact1 hactOne hactMul hactComp hσ K r hb
    (Record.runStarts (𝐂) K r) hS0 hi hm (Record.evalProgram (𝐂) 𝐄 K r) hws₂ _ hW I
    (evalBase (𝐂) 𝐄 K r i) (𝐄.labCl s b) (𝐄.labCu s) (𝐄.labDp s) (𝐄.labSl s) rfl hleg hpl stripL (hSl s) (hDp s)
    (hDl s) htree leafL (hDlL s) htm
  obtain rfl := Option.some.inj (hbody.symm.trans he₁)
  have hDG := decGood_islandBody I (fun l d h => kitDec_input_nil X h) _ 0 _ hbody
  have hUe := unitsOnly_nodePlus (𝐂) r.program (fun j o a => legOne_stdLegS (𝐂) r.program _ _ i j o a) K _ _ hc₀
  rw [hone, htwo] at hUe
  simp only [hwl] at hUe
  have hUtm := unitsOnly_treeMap (𝐂) r.program (fun j o a => legOne_stdLegS (𝐂) r.program _ _ i j o a) s t 2 tm htm
  have hxl : x ∈ (𝐂).letters := hxmem
  exact hsegS_detached_added (𝐂) hlo hM hactOne srcs bwd rk hbwd s (lg i 0) ((𝐂).idLegs r.program)
    (fun o a => legOne_stdLegS (𝐂) r.program _ _ i 0 o a) kincl kone ktwo x ((𝐂).colourLetter s true)
    ((𝐂).colourLetter s false) hxleg
    (fun o a ha => hlegOne i 0 o a (by
      rcases ha with rfl | rfl | rfl
      · exact hxl
      · exact (𝐂).colourLetter_mem s true
      · exact (𝐂).colourLetter_mem s false))
    (fun o => by
      rcases hlegOne i 0 o x hxl with h | h | ⟨w, hw, hl⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr ⟨w, hw, ?_⟩)
        rw [hws₂ w (by
          simp only [hlg, PlusCatalogue.stdLegS, PlusCatalogue.stdLeg] at hw
          split_ifs at hw <;> cases hw
          exact leafAddr_lt_plusProgram (𝐂) r.program x)]
        exact hl)
    (fun o a => ⟨_, rfl, fun ha => by
      rcases ha with rfl | rfl <;>
        simp [portWordAt, (𝐂).word_leafAddr r.program _ ((𝐂).colourLetter_mem _ _)]⟩)
    I (kitForced X 𝐁 𝐕) c₁ stripL hH
    (fun ρ' vb' o' S' Tg' h1 h2 hc he => paintOK_treeMap_pal lg hlegOne hactOne hcolF hemp0 (Or.inl rfl) i t 2 tm.1
      tm.2 htm ρ' vb' o' S' Tg' h1 h2 hc he)
    (fun ρ' => crossOK_treeMap (𝐂) r.program s lg hleg1 hleaf i t 2 tm.1 tm.2 htm htreeOK ρ')
    (cupPair_treeMap (Cat := 𝐂) (ws₀ := r.program) (s := s) lg hnocup hleaf i t 2 tm.1 tm.2 htm)
    hcolT hcolF hemp0 hYs htwoL.1 htwoL.2 htmT hpC hemp hSR.2 hval hbody (hDp s) (fun _ => hDl s) (fun _ => hSl s)
    hplace htypE.2.2.1.2.1.2.1 hstripT hfk (kitForced_eqOne X 𝐁 𝐕 s hkone) (kitForced_eqTwo X 𝐁 𝐕 s hktwo) hUe hUtm
    (treeMap_not_occComp (𝐂) r.program s t 2 tm htm) hTU leafL hRM hleafT (decGood_input hDG) hSrc hSep hBwd hInj

end Kit

end SymPlGH.Paper.Section14Record
