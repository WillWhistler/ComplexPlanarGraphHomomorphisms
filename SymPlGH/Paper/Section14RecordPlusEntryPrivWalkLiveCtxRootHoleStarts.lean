module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxRootHoleDetached
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintKitStart
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintFixedStart
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingHoleSourcesLen
public import SymPlGH.Paper.Section14RecordPlusEntryPrivTablePorts
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigKitTree
public import SymPlGH.Paper.Section14RecordPlusEntrySitesSeparate

/-!
# Chains inside the holes from corresponding starts of the readers and of the legs read backwards, at the closed
records of the run (Section 14.10, Lemmas 14.46 and 14.47; Lemma 14.37)

At a closed record of the run of Lemma 14.23, at the route kit, along a matched context of `D⁺` and its evaluation
expression whose holes are its sites, every chain of `D⁺` inside a hole from a letter of the hole to a boundary letter
is a chain with share steps of the evaluation expression from a corresponding start of the readers and of the legs read
backwards (`addedStartCorr`): at a detached node by `kit_hsegS_detached`, with the sources of the comparison at the
hole (`srcIn_reach`), separate (`sitesSeparate_siteFrom`), the leg of the rank of an added private variable at its
hole (`kit_added_ends`, `kit_added_reader_len`) and distinct legs of distinct added variables (`bwdLegLetter_inj`)
(`route_hsegSDetached`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Kit

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐕" => ClassVariant D DL DR C
set_option hygiene false in
local notation "𝐱" => concExtra X
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)) (routeRail X) (plusIslandTableI X (routeBlocks X) (routeBanks X))
set_option hygiene false in
local notation "𝐏𝐒" => privPasses X 𝐑 (coreLeafL (𝐤)) ws
set_option hygiene false in
local notation "𝐓𝐓" => privTabTurns (plusTrLabel X 𝐑) (coreStripL (𝐤)) (coreLeafL (𝐤)) ws
set_option hygiene false in
local notation "𝐝" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
set_option hygiene false in
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X (routeTyping X) (concExtra X))
set_option hygiene false in
local notation "𝐂𝐚" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐫𝐤" => recordKit X Cp.tagPeriod
set_option hygiene false in
local notation "𝐬𝐭" => Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X Cp.tagPeriod) r
set_option hygiene false in
local notation "𝐞𝐯" => (Record.evalWith (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r).2
set_option hygiene false in
local notation "𝐰𝐬" => Record.tws (𝐂𝐚) (𝐫𝐤) r
set_option hygiene false in
local notation "𝐰𝐬𝐩" => (Record.evalWith (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r).1
set_option hygiene false in
local notation "𝐃𝐩" => Record.plusD (𝐂𝐚) (𝐫𝐤) r
set_option hygiene false in
local notation "𝐒𝐒" => Record.SpecSite (𝐂𝐚) ((𝐂𝐚).stdLegS r.program (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭)) (𝐫𝐤) (𝐄) r
set_option hygiene false in
local notation "𝐬𝐫𝐜𝐬" => (siteFrom (𝐐).X (𝐰𝐬) (fun l : ℕ => l = plusTrLabel X (routeTyping X))
    (islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
      ((𝐐).code (1 : (plusTDatum X (routeTyping X) (concExtra X)).Perms))) (𝐃𝐩) (𝐞𝐯)).1
set_option hygiene false in
local notation "𝐲𝐩" => fillTuple dflt (𝐬𝐫𝐜𝐬) yP w
set_option hygiene false in
local notation "𝐬𝐫𝐜𝐬𝐅" => (siteFrom (𝐐).X (𝐰𝐬) (fun l : ℕ => l = plusTrLabel X (routeTyping X))
    (islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
      ((𝐐).code (1 : (plusTDatum X (routeTyping X) (concExtra X)).Perms))) (𝐃𝐩) (𝐞𝐯)).2

set_option hygiene false in
local notation "𝐢𝐬𝐥" => islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
  ((𝐐).code (1 : (plusTDatum X (routeTyping X) (concExtra X)).Perms))
set_option hygiene false in
local notation "𝐋𝐭" => (fun l : ℕ => l = plusTrLabel X (routeTyping X))
set_option hygiene false in
local notation "𝐒𝐂" => addedStartCorr Kc (𝐬𝐫𝐜𝐬) (Record.bwdLegLetter (𝐂𝐚) (𝐫𝐤) r) (addedRank (𝐬𝐫𝐜𝐬))

set_option maxHeartbeats 8000000 in
/-- **Chains inside a hole holding a detached node from a letter of the hole are chains with share steps of the
evaluation expression from a corresponding start of the readers and of the legs read backwards** at a
closed record of the run, at the route kit (Lemma 14.47; the hypothesis `hseg` of `letterChain_splice` at a hole
of a detached node): along a matched context of `D⁺` and its evaluation expression whose holes are its sites, at a public
tuple with the forced values of the comparison and the private tuple filled from it along the sources, a chain of `D⁺`
inside the hole between two boundary letters is a chain with share steps of the evaluation expression between the
corresponding letters, with the same move up to the moves by the sites. -/
theorem route_hsegSDetached {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (ws : WordProgram) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (hwsE : ws = 𝐰𝐬𝐩)
    (couponOutL : Equiv.Perm 𝐕 → Fin (𝐐).R.signature.coupons → (plusTDatum X 𝐑 𝐱).Perms → TSel (𝐐).R.readerCount →
      TSel (𝐐).R.readerCount) (carries : Fin (𝐐).R.signature.coupons → Bool)
    (dflt : Fin 𝐝) (yP w : List (Fin 𝐝)) (hyl : yP.length = nVars (𝐃𝐩)) (hForced : ForcedOK (𝐬𝐫𝐜𝐬𝐅) yP)
    (hEv : (CExpr.expandVars (𝐗) ws (𝐞𝐯)).isSome)
    {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → Equiv.Perm 𝐕 → List (Fin 𝐝) → TSel (𝐐).R.readerCount →
      TSel (𝐐).R.readerCount} {tt tt' : List (Fin 𝐝)} {σ : TSel (𝐐).R.readerCount}
    (Kc : SiteCtx (𝐐).R.signature) (hKL : Kc.fillL = 𝐃𝐩) (hKR : Kc.fillR = 𝐞𝐯) (hHO : Kc.HolesOK (𝐒𝐒))
    (hM : CtxMatch (concTL X) (concReaders X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) couponOutL carries (𝐐).X (𝐗) (𝐰𝐬) ws (𝐜𝐮) (𝐜𝐮)
      tabF tabF' yP (𝐲𝐩) tt tt' Kc 0 0 0 0 1 σ)
    (e e' : CExpr (𝐐).R.signature) (vbE vbE' : ℕ) (ρE : Equiv.Perm 𝐕) (oE oE' : ℕ)
    (hH : CtxHole (concTL X) (𝐐).X (𝐰𝐬) Kc 0 0 1 0 0 e e' vbE vbE' ρE oE oE')
    (iD : ℕ) (tD : RTree) (wD : ℕ) (hi : r.exprs.getD iD (.cup 0) = .detached tD wD)
    (hp : (𝐂𝐚).nodePlus r.program ((𝐂𝐚).stdLegS r.program (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭)) (𝐫𝐤)
      (r.exprLegs (𝐫𝐤)) (fun _ => none) iD (.detached tD wD) = some e)
    (hq : evalIsland (𝐂𝐚) (𝐄) (𝐫𝐤) ((𝐂𝐚).stdLegS r.program (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭)) r iD tD wD = some e') :
    ∀ (u : ℕ × ℕ) (bv : Bool) (jv : ℕ) (v v' : ℕ × ℕ) (s : List (FlowStep × Bool)),
      oE ≤ u.1 → u.1 < oE + leafCount e → holeBnd (𝐰𝐬) e oE bv jv = some v → holeBnd ws e' oE' bv jv = some v' →
      LetterChainIn (ws := (𝐰𝐬)) (passes := (plusPasses (𝐰𝐬))) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) Kc.fillL
        u s v →
      ∃ u' s', 𝐒𝐂 u u' ∧ LetterChainS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) Kc.fillR u' s' v' ∧
        (holeCorr (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐗) ws ρE e' vbE' (𝐲𝐩) bv jv)⁻¹ *
            chainTransportS (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (inPC (concTL X) (𝐗) ws) (outPC (concTL X) (𝐗) ws) (𝐗) ws 1
              Kc.fillR (𝐲𝐩) s' =
          (holeCorr (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐐).X (𝐰𝐬) ρE e vbE yP bv jv)⁻¹ *
            chainTransport (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (inPC (concTL X) (𝐐).X (𝐰𝐬)) (outPC (concTL X) (𝐐).X (𝐰𝐬))
              (𝐐).X (𝐰𝐬) 1 Kc.fillL yP s := by
  subst hwsE
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, -, -, -⟩ := H.concrete.pieces.outcome_spec h
  obtain ⟨hwt, hcov, hroot, -⟩ := outcome_facts (𝐂𝐚) (𝐫𝐤) hinv hplus hcl
  have hSiteT : ∀ (e e' : CExpr (𝐐).R.signature) (l : ℕ) (s t : ℕ × Bool), (𝐒𝐒) e e' → e' = .table l s t →
      l = plusTrLabel X 𝐑 := fun e e' l s t hS he =>
    specSite_not_table (𝐂𝐚) (𝐄) (𝐫𝐤) r _ (fun l : ℕ => l = plusTrLabel X 𝐑) e e' l s t hS he
  obtain ⟨hyl1, hyl2, hsrc, hok⟩ := kit_holeSlices X Cp.tagPeriod hinv hplus hcl hSiteT Kc hHO hKL hKR hH
    (nodePlus_detached_comp (𝐂𝐚) (𝐫𝐤) _ _ _ _ hp) (evalIsland_tensor (𝐂𝐚) (𝐄) (𝐫𝐤) _ r hq) dflt yP w
    (by rw [hKL]; exact hyl)
  rw [hKL, hKR] at hyl2 hsrc hok
  have hlt : iD < r.exprs.length := by
    by_contra hn
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hi
    cases hi
  have hcovN : (𝐂𝐚).NodeCovered r.program (𝐫𝐤) (.detached tD wD) := by
    refine hcov _ ?_
    rw [← hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact List.getElem_mem hlt
  obtain ⟨more, hmore⟩ := evalProgram_eq_append (𝐂𝐚) (𝐄) (𝐫𝐤) r
  obtain ⟨⟨Ep, psp⟩, hEp⟩ := Option.isSome_iff_exists.mp (kit_plus_root X (𝐫𝐤) r (𝐬𝐭) hwt hcov hroot).2
  obtain ⟨⟨Ee, pse⟩, hEe⟩ := Option.isSome_iff_exists.mp hEv
  obtain ⟨iE, iE', hE1, hE2⟩ := posAtL_ctxHole (privLetterOf_eq X (routeBlocks X) (routeBanks X)) hH hM
    (PosAtL.refl (outP := outPC (concTL X) (𝐐).X (𝐰𝐬)) (ρ := 1) (c := Kc.fillL))
    (PosAtL.refl (outP := outPC (concTL X) (𝐗) (𝐰𝐬𝐩)) (ρ := 1) (c := Kc.fillR))
  have htyp : LetTyped (𝐐).X (𝐰𝐬) e := letTyped_posAtL hE1 (by rw [hKL]; exact letTyped_of_expandVars _ _ _ hEp)
  have htypE : LetTyped (𝐗) (𝐰𝐬𝐩) e' := letTyped_posAtL hE2 (by rw [hKR]; exact letTyped_of_expandVars _ _ _ hEe)
  have hσ : ∀ s c, (concTL X).σ ((𝐐).X.letterOf ((𝐂𝐚).colourLetter s c)) = 1 := fun s c => by
    rw [kitCatalogue_colourLetter X (routeBlocks X) (routeBanks X) s c]
    exact kit_sigma_colour X 𝐑 𝐱 s c
  obtain ⟨l1, l2, l3, l4, l5⟩ := kitStripL_labels X (routeBlocks X) (routeBanks X)
  obtain ⟨a1, a2, a3, a4⟩ := plusAct_laws X
  -- the sources of the comparison at the hole
  have h₀ : VarsInv (𝐐).X (𝐰𝐬) (𝐋𝐭) (chainOrIsland (𝐢𝐬𝐥)) ([] : List (Fin (𝐐).labels))
      ([] : List (Fin (𝐐).labels)) Kc.fillL Kc.fillR 0 0 := by
    rw [hKL, hKR]
    exact ⟨lenGood_plusWith_outcome X Cp.tagPeriod hinv hplus hcl, ⟨_, _, hEp⟩,
      tablesIn_plusD_outcome X Cp.tagPeriod hinv hplus hcl, fun j i _ => by simp⟩
  have hr₀ : PairReach (concTL X) (concReaders X) (textLabelCode (plusTDatum X (𝐑) (𝐱))) (plusAct X (𝐑) (𝐱))
      (fun _ _ _ s => s) (𝐐).X (𝐐).X (𝐰𝐬) (𝐰𝐬) (𝐜𝐮) (𝐜𝐮)
      (fun _ _ _ _ _ s => s) [] [] (𝐒𝐒) Kc.fillL Kc.fillR 1 [] Kc.fillL Kc.fillR 0 0 0 0 0 0 0 0 1 [] := .root
  obtain ⟨tbE, tbE', obE, obE', σE, hrE⟩ := pairReach_ctxHole hH hHO hr₀
  have hSE := srcIn_reach (special := chainOrIsland (𝐢𝐬𝐥)) hSiteT h₀ hrE
  have hsrcs : (pairSites (𝐐).X (𝐰𝐬) (SpecL (𝐋𝐭)) (chainOrIsland (𝐢𝐬𝐥)) Kc.fillL Kc.fillR).1 = 𝐬𝐫𝐜𝐬 := by
    rw [hKL, hKR]; try rfl
  obtain ⟨a₁, b₁, he⟩ := nodePlus_detached_comp (𝐂𝐚) (𝐫𝐤) _ _ _ _ hp
  obtain ⟨c₁', c₂', he'⟩ := evalIsland_tensor (𝐂𝐚) (𝐄) (𝐫𝐤) _ r hq
  have hps : ∀ c : CExpr (𝐐).R.signature, (∃ f g, c = .comp f g) →
      pairSites (𝐐).X (𝐰𝐬) (SpecL (𝐋𝐭)) (chainOrIsland (𝐢𝐬𝐥)) c e' = (𝐢𝐬𝐥) c e' := by
    rintro c ⟨f, g, rfl⟩
    rw [he']
    exact pairSites_comp_tensor _ _ _ _ _ _ _ _
  have hSrc : ∀ (jl : ℕ) (o : Option ℕ), ((𝐢𝐬𝐥) e e').1[jl]? = some o → (𝐬𝐫𝐜𝐬)[vbE' + jl]? = some (o.map (· + vbE)) := by
    intro jl o ho
    have := hSE jl o (by erw [hps e ⟨a₁, b₁, he⟩]; exact ho)
    erw [hsrcs] at this; exact this
  have hSep : ∀ (i₁ i₂ v : ℕ), (𝐬𝐫𝐜𝐬)[i₁]? = some (some v) → (𝐬𝐫𝐜𝐬)[i₂]? = some (some v) → i₁ = i₂ :=
    fun i₁ i₂ v h1 h2 => (sitesSeparate_siteFrom (𝐐).X (𝐰𝐬) (𝐋𝐭) (kitForced X (routeBlocks X) (routeBanks X))
      ((𝐐).code (1 : (plusTDatum X (routeTyping X) (concExtra X)).Perms)) (𝐃𝐩) (𝐞𝐯)).2 i₁ i₂ v h1 h2
  have hAE := kit_added_ends X Cp.tagPeriod hinv hplus hcl Kc hKL hKR hHO
  -- the legs read backwards of the added private variables at the hole
  have hBwd : ∀ j, (𝐬𝐫𝐜𝐬)[j]? = some none → (∃ z, (z, j) ∈ varLetters Kc.fillR 0 0) →
      oE ≤ (Record.bwdLegLetter (𝐂𝐚) (𝐫𝐤) r (addedRank (𝐬𝐫𝐜𝐬) j)).1 →
      (Record.bwdLegLetter (𝐂𝐚) (𝐫𝐤) r (addedRank (𝐬𝐫𝐜𝐬) j)).1 < oE + leafCount e → vbE' ≤ j ∧ j < vbE' + nVars e' ∧
      ∃ (cA : CExpr (𝐐).R.signature) (vbA q : ℕ), LegRel LegUp e cA ∧
        ((wrapUnits cA).map WrapUnit.nVars).sum = nVars cA ∧ ((𝐢𝐬𝐥) cA e').1.length = nVars e' ∧
        ((𝐢𝐬𝐥) cA e').1[j - vbE']? = some (some q) ∧
        (((Record.bwdLegLetter (𝐂𝐚) (𝐫𝐤) r (addedRank (𝐬𝐫𝐜𝐬) j)).1, 1), vbA + q) ∈ varLetters cA vbA oE := by
    intro j hj hjz h1 h2
    have hj' : (pairSites (𝐐).X (𝐰𝐬) (SpecL (𝐋𝐭)) (chainOrIsland (𝐢𝐬𝐥)) Kc.fillL Kc.fillR).1[j]? = some none := by
      erw [hsrcs]; exact hj
    obtain ⟨-, e₂, e₂', vbE₂, vbE₂', ρE₂, oE₂, oE₂', hH₂, hb1, hb2, hj1, hj2, -⟩ := hAE j hjz hj'
    erw [hsrcs] at hb1 hb2
    obtain ⟨-, he₂', -, hvb₂', -, -, -⟩ := ctxHole_unique hH hH₂ h1 h2 hb1 hb2
    rw [he₂', hvb₂'] at hj2
    rw [hvb₂'] at hj1
    obtain ⟨cA, vbA, q, ℓ, hLU, hl1, hl2, hq', hmem, -, hbl⟩ :=
      kit_added_reader_len X Cp.tagPeriod hinv hplus hcl Kc hKL hKR hHO j hj' hH hj1 hj2
    have hcA : ∃ f g, cA = .comp f g := by
      rw [he] at hLU
      obtain ⟨fA, gA, rfl, -, -⟩ := legUp_comp_inv hLU
      exact ⟨fA, gA, rfl⟩
    erw [hps cA hcA] at hl1 hl2 hq'
    erw [hsrcs] at hbl
    refine ⟨hj1, hj2, cA, vbA, q, hLU, ?_, hl2, hq', by rw [hbl]; exact hmem⟩
    rw [← hl1]
    simp only [islandSitesB, islandSites, length_unitsForced_eq]
    rfl
  have hInj : ∀ j j', (𝐬𝐫𝐜𝐬)[j]? = some none → (𝐬𝐫𝐜𝐬)[j']? = some none → (∃ z, (z, j) ∈ varLetters Kc.fillR 0 0) →
      (∃ z, (z, j') ∈ varLetters Kc.fillR 0 0) →
      Record.bwdLegLetter (𝐂𝐚) (𝐫𝐤) r (addedRank (𝐬𝐫𝐜𝐬) j) = Record.bwdLegLetter (𝐂𝐚) (𝐫𝐤) r (addedRank (𝐬𝐫𝐜𝐬) j') →
      j = j' := by
    intro j j' hj hj' hjz hjz' heq
    have hk := (hAE j hjz (by erw [hsrcs]; exact hj)).1
    have hk' := (hAE j' hjz' (by erw [hsrcs]; exact hj')).1
    erw [hsrcs] at hk hk'
    exact bwdLegLetter_inj (𝐂𝐚) (𝐫𝐤) r (𝐬𝐫𝐜𝐬) hj hj' hk hk' heq
  -- the leaf tables of the evaluation expression
  have hin : ∀ j l, r.exprLegs (𝐫𝐤) j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program := by
    intro j l hl it hit
    by_cases hj : j < r.exprs.length
    · obtain ⟨src, tgt, hlg, -, -, hall⟩ := hwt j hj
      rw [hlg] at hl
      cases hl
      exact hall it hit
    · rw [exprLegs_none_of_ge (by omega)] at hl
      cases hl
  have hleafT : ∀ (p l : ℕ) (s₁ t₁ : ℕ × Bool) (j : ℕ), (p, CExpr.table l s₁ t₁) ∈ leavesFrom Kc.fillR 0 →
      coreLeafL (𝐤) l = true → j < (portWordAt (𝐰𝐬𝐩) t₁).length →
      privPasses X 𝐑 (coreLeafL (𝐤)) (𝐰𝐬𝐩) l s₁ t₁ j ∧
        tableCont (𝐰𝐬𝐩) s₁ (portWordAt (𝐰𝐬𝐩) s₁).length j = 1 + j := by
    intro p l s₁ t₁ j hpl hl hj
    have hcont := kit_privLeafCont_leaf X (routeBlocks X) (routeBanks X) (𝐫𝐤) r hcov
      (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X) r.program) hin (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭) (𝐰𝐬𝐩)
      ⟨[], (List.append_nil _).symm⟩ (routeRail X) hEe (by rw [hKR] at hpl; exact hpl) hl j hj
    exact ⟨Or.inr ⟨hl, hj, hcont⟩, by rw [hcont]; omega⟩
  exact kit_hsegS_detached X (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐗) (privLetterOf_eq X (routeBlocks X) (routeBanks X))
    ((𝐐).code (1 : (plusTDatum X 𝐑 𝐱).Perms)) (Expr.decodePerm_code _ _) a1 a2 a3 a4 hσ (𝐫𝐤)
    (recordKit_detached_src_false X Cp.tagPeriod) r hinv.backward more hmore hi hcovN hp hq htyp hM hH hyl1 hyl2
    (hok hForced) hsrc (kitStripL X (routeBlocks X) (routeBanks X)) l1 l2 l3 l4 l5 htypE
    (fun p l s₁ t₁ hpl hl => kit_stripTablesL X (routeBlocks X) (routeBanks X) (routeRail X) (𝐰𝐬𝐩) (c := 𝐞𝐯)
      hEv (𝐂𝐚).transLabel p l s₁ t₁ (by rw [← hKR]; exact hpl) hl)
    (𝐬𝐫𝐜𝐬) (Record.bwdLegLetter (𝐂𝐚) (𝐫𝐤) r) (addedRank (𝐬𝐫𝐜𝐬)) (bwdLegLetter_snd (𝐂𝐚) (𝐫𝐤) r) hSrc hSep hBwd hInj
    (coreLeafL (𝐤)) (fun s' => coreLeafL_labDl X s') hleafT

section Chains

variable {n : ℕ} {S : CouponSignature n}

/-- **The private source of a leg of a chain carrying a variable**: the number of the legs before it carrying one. -/
theorem chainSrc_getElem_of_flag : ∀ (g : CExpr S) (o' : ℕ), (chainFlags g).getD o' false = true →
    (chainSrc g)[o']? = some (some (((chainFlags g).take o').count true))
  | .tensor l rest, 0, h => by
      simp only [chainFlags, List.getD_cons_zero] at h
      simp [chainSrc, h]
  | .tensor l rest, o' + 1, h => by
      simp only [chainFlags, List.getD_cons_succ] at h
      have ih := chainSrc_getElem_of_flag rest o' h
      rcases Bool.eq_false_or_eq_true (isReadLeg l) with hl | hl
      · simp [chainSrc, hl, shiftSrc, ih, chainFlags, List.take_succ_cons]
        try omega
      · simp [chainSrc, hl, ih, chainFlags, List.take_succ_cons]
  | .comp _ _, _, h | .occ _, _, h | .read _, _, h | .select _, _, h | .table _ _ _, _, h | .identity _, _, h
  | .cup _, _, h | .cap _, _, h => by simp [chainFlags] at h

theorem count_take_lt_of_getD {l : List Bool} {j : ℕ} (h : l.getD j false = true) :
    (l.take j).count true < l.count true := by
  obtain ⟨hj, hg⟩ := mem_of_getD_true h
  have e : l = l.take j ++ l.drop j := (List.take_append_drop j l).symm
  have hd : l.drop j = true :: l.drop (j + 1) := by
    rw [List.drop_eq_getElem_cons hj]
    congr 1
    exact Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hg)
  conv_rhs => rw [e, hd]
  simp

end Chains

set_option maxHeartbeats 8000000 in
/-- **Chains inside a hole holding a fixed tensor from a letter of the hole are chains with share steps of the
evaluation expression from a corresponding start of the readers and of the legs read backwards** at a closed record of
the run, at the route kit (Lemma 14.47; the hypothesis `hsegS` of `letterChain_splice_start` at a hole of a
fixed node): the readers of the source legs are kept at the same legs, the readers of the target legs at the letters
of the selection of the evaluation, and an added private variable at the hole is the selection at the identity leg of
the target read backwards at the leg of its rank (`kit_added_ends`). -/
theorem route_hsegSFixed {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (ws : WordProgram) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (hwsE : ws = 𝐰𝐬𝐩)
    (couponOutL : Equiv.Perm 𝐕 → Fin (𝐐).R.signature.coupons → (plusTDatum X 𝐑 𝐱).Perms → TSel (𝐐).R.readerCount →
      TSel (𝐐).R.readerCount) (carries : Fin (𝐐).R.signature.coupons → Bool)
    (dflt : Fin 𝐝) (yP w : List (Fin 𝐝))
    {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → Equiv.Perm 𝐕 → List (Fin 𝐝) → TSel (𝐐).R.readerCount →
      TSel (𝐐).R.readerCount} {tt tt' : List (Fin 𝐝)} {σ : TSel (𝐐).R.readerCount}
    (Kc : SiteCtx (𝐐).R.signature) (hKL : Kc.fillL = 𝐃𝐩) (hKR : Kc.fillR = 𝐞𝐯) (hHO : Kc.HolesOK (𝐒𝐒))
    (hM : CtxMatch (concTL X) (concReaders X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) couponOutL carries (𝐐).X (𝐗) (𝐰𝐬) ws (𝐜𝐮) (𝐜𝐮)
      tabF tabF' yP (𝐲𝐩) tt tt' Kc 0 0 0 0 1 σ)
    (e e' : CExpr (𝐐).R.signature) (vbE vbE' : ℕ) (ρE : Equiv.Perm 𝐕) (oE oE' : ℕ)
    (hH : CtxHole (concTL X) (𝐐).X (𝐰𝐬) Kc 0 0 1 0 0 e e' vbE vbE' ρE oE oE')
    (iF tF : ℕ) (sF gF : List ℕ)
    (hx : r.exprs.getD iF (.cup 0) = .fixed tF sF gF ∨ r.exprs.getD iF (.cup 0) = .fixedMap tF sF gF)
    (hp : (𝐂𝐚).nodePlus r.program ((𝐂𝐚).stdLegS r.program (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭)) (𝐫𝐤)
      (r.exprLegs (𝐫𝐤)) (fun _ => none) iF (r.exprs.getD iF (.cup 0)) = some e)
    (hq : evalNode (𝐂𝐚) (𝐄) (𝐫𝐤) ((𝐂𝐚).stdLegS r.program (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭)) r (r.exprLegs (𝐫𝐤))
      (fun _ => none) iF (r.exprs.getD iF (.cup 0)) = some e') :
    ∀ (u : ℕ × ℕ) (bv : Bool) (jv : ℕ) (v v' : ℕ × ℕ) (s : List (FlowStep × Bool)),
      oE ≤ u.1 → u.1 < oE + leafCount e → holeBnd (𝐰𝐬) e oE bv jv = some v → holeBnd ws e' oE' bv jv = some v' →
      LetterChainIn (ws := (𝐰𝐬)) (passes := (plusPasses (𝐰𝐬))) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) Kc.fillL
        u s v →
      ∃ u' s', 𝐒𝐂 u u' ∧ LetterChainS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) Kc.fillR u' s' v' ∧
        (holeCorr (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐗) ws ρE e' vbE' (𝐲𝐩) bv jv)⁻¹ *
            chainTransportS (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (inPC (concTL X) (𝐗) ws) (outPC (concTL X) (𝐗) ws) (𝐗) ws 1
              Kc.fillR (𝐲𝐩) s' =
          (holeCorr (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐐).X (𝐰𝐬) ρE e vbE yP bv jv)⁻¹ *
            chainTransport (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (inPC (concTL X) (𝐐).X (𝐰𝐬)) (outPC (concTL X) (𝐐).X (𝐰𝐬))
              (𝐐).X (𝐰𝐬) 1 Kc.fillL yP s := by
  subst hwsE
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, -, -, -⟩ := H.concrete.pieces.outcome_spec h
  obtain ⟨hwt, hcov, hroot, -⟩ := outcome_facts (𝐂𝐚) (𝐫𝐤) hinv hplus hcl
  have hSiteT : ∀ (e e' : CExpr (𝐐).R.signature) (l : ℕ) (s t : ℕ × Bool), (𝐒𝐒) e e' → e' = .table l s t →
      l = plusTrLabel X 𝐑 := fun e e' l s t hS he =>
    specSite_not_table (𝐂𝐚) (𝐄) (𝐫𝐤) r _ (fun l : ℕ => l = plusTrLabel X 𝐑) e e' l s t hS he
  obtain ⟨more, hmore⟩ := evalProgram_eq_append (𝐂𝐚) (𝐄) (𝐫𝐤) r
  obtain ⟨⟨Ep, psp⟩, hEp⟩ := Option.isSome_iff_exists.mp (kit_plus_root X (𝐫𝐤) r (𝐬𝐭) hwt hcov hroot).2
  obtain ⟨iE, iE', hE1, hE2⟩ := posAtL_ctxHole (privLetterOf_eq X (routeBlocks X) (routeBanks X)) hH hM
    (PosAtL.refl (outP := outPC (concTL X) (𝐐).X (𝐰𝐬)) (ρ := 1) (c := Kc.fillL))
    (PosAtL.refl (outP := outPC (concTL X) (𝐗) (𝐰𝐬𝐩)) (ρ := 1) (c := Kc.fillR))
  set lg := (𝐂𝐚).stdLegS r.program (Record.fwdOut (𝐂𝐚) (𝐫𝐤) r) (𝐬𝐭) iF 0 with hlg
  set U := (𝐂𝐚).flatW (legWord r.program sF) with hU
  set V := (𝐂𝐚).flatW (legWord r.program gF) with hV
  have hUl : ∀ a ∈ U, a ∈ (𝐂𝐚).letters := flatW_mem_letters (𝐂𝐚) _
  have hVl : ∀ a ∈ V, a ∈ (𝐂𝐚).letters := flatW_mem_letters (𝐂𝐚) _
  -- the fixed tensor and its evaluation
  obtain ⟨k, hk, rfl, rfl⟩ : ∃ k, (𝐂𝐚).fixed tF (legWord r.program sF) (legWord r.program gF) = some k ∧
      e = (𝐂𝐚).wrapOcc r.program lg k U V ∧
      e' = .comp ((𝐂𝐚).readsAt r.program lg 0 U) (.comp (.occ k) (.select (V.map (𝐐).X.letterOf))) := by
    rcases hx with hx | hx <;> rw [hx] at hp hq <;>
      simp only [PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt, evalNode, evalFixed] at hp hq <;>
      (cases hk : (𝐂𝐚).fixed tF (legWord r.program sF) (legWord r.program gF) with
        | none => rw [hk] at hp; cases hp
        | some k =>
            rw [hk] at hp hq
            exact ⟨k, rfl, (Option.some.inj hp).symm, (Option.some.inj hq).symm⟩)
  -- the legs
  have hws₂ : ∀ p : ℕ × Bool, p.1 < ((𝐂𝐚).plusProgram r.program).length →
      portWordAt (𝐰𝐬𝐩) p = portWordAt ((𝐂𝐚).plusProgram r.program) p := fun p hp => by
    show portWordAt (Record.evalProgram (𝐂𝐚) (𝐄) (𝐫𝐤) r) p = _
    rw [hmore]; exact portWordAt_append_lt _ more p hp
  have hlegOne : ∀ o a, a ∈ (𝐂𝐚).letters → PaintLegOne ((𝐂𝐚).plusProgram r.program) (lg o a) ∧
      PaintLegOne (𝐰𝐬𝐩) (lg o a) := by
    intro o a ha
    simp only [hlg, PlusCatalogue.stdLegS, PlusCatalogue.stdLeg]
    split_ifs
    · exact ⟨Or.inr (Or.inl ⟨_, rfl⟩), Or.inr (Or.inl ⟨_, rfl⟩)⟩
    · exact ⟨Or.inl ⟨_, rfl⟩, Or.inl ⟨_, rfl⟩⟩
    · refine ⟨Or.inr (Or.inr ⟨_, rfl, by simp [portWordAt, (𝐂𝐚).word_leafAddr r.program _ ha]⟩),
        Or.inr (Or.inr ⟨_, rfl, ?_⟩)⟩
      rw [hws₂ _ (leafAddr_lt_plusProgram (𝐂𝐚) r.program a)]
      simp [portWordAt, (𝐂𝐚).word_leafAddr r.program _ ha]
  have hlw : Record.legWords (𝐂𝐚) (𝐫𝐤) r iF 0 = some (U, V) := by
    unfold Record.legWords
    rcases hx with hx | hx <;> rw [hx] <;> simp [hk] <;> exact ⟨rfl, rfl⟩
  have hfo : ∀ j, j < U.length → Record.fwdOut (𝐂𝐚) (𝐫𝐤) r iF 0 j = false := by
    intro j hj
    unfold Record.fwdOut
    rw [hlw]
    simp [fwdOutLeg]
    omega
  have hu0 : ∀ (j : ℕ) (a : Letter), U[j]? = some a → (∃ b, lg j a = .read b) ∨ ∃ w, lg j a = .identity w := by
    intro j a ha
    have hj := (List.getElem?_eq_some_iff.mp ha).1
    simp only [hlg, PlusCatalogue.stdLegS, hfo j hj, Bool.false_eq_true, ↓reduceIte, PlusCatalogue.stdLeg]
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  have hemp : (portWordAt (𝐰𝐬) ((𝐂𝐚).emptyAddr r.program, false)).length = 0 := by
    show (portWordAt ((𝐂𝐚).plusProgram r.program) ((𝐂𝐚).emptyAddr r.program, false)).length = 0
    rw [portWordAt_emptyLeaf (𝐂𝐚) r.program]; try rfl
  have hemp' : (portWordAt (𝐰𝐬𝐩) ((𝐂𝐚).emptyAddr r.program, false)).length = 0 := by
    rw [hws₂ _ (emptyAddr_lt_plusProgram (𝐂𝐚) r.program)]; exact hemp
  have hlI : ∀ o a, LegOne (lg o a) := fun o a => legOne_stdLegS (𝐂𝐚) r.program _ _ iF 0 o a
  have hR1 : LegChainOne ((𝐂𝐚).readsAt r.program lg 0 U) := legChainOne_readsAt (𝐂𝐚) r.program lg hlI 0 U
  have hR2 : LegChainOne ((𝐂𝐚).readsAt r.program lg U.length V) := legChainOne_readsAt (𝐂𝐚) r.program lg hlI _ V
  have hlc1 : leafCount ((𝐂𝐚).readsAt r.program lg 0 U) = U.length + 1 :=
    leafCount_readsAt_one (𝐂𝐚) r.program lg U 0 (fun o a ha => (hlegOne o a (hUl a ha)).1)
  have hlc2 : leafCount ((𝐂𝐚).readsAt r.program lg U.length V) = V.length + 1 :=
    leafCount_readsAt_one (𝐂𝐚) r.program lg V _ (fun o a ha => (hlegOne o a (hVl a ha)).1)
  -- the sources of the comparison at the hole
  have h₀ : VarsInv (𝐐).X (𝐰𝐬) (𝐋𝐭) (chainOrIsland (𝐢𝐬𝐥)) ([] : List (Fin (𝐐).labels))
      ([] : List (Fin (𝐐).labels)) Kc.fillL Kc.fillR 0 0 := by
    rw [hKL, hKR]
    exact ⟨lenGood_plusWith_outcome X Cp.tagPeriod hinv hplus hcl, ⟨_, _, hEp⟩,
      tablesIn_plusD_outcome X Cp.tagPeriod hinv hplus hcl, fun j i _ => by simp⟩
  have hr₀ : PairReach (concTL X) (concReaders X) (textLabelCode (plusTDatum X (𝐑) (𝐱))) (plusAct X (𝐑) (𝐱))
      (fun _ _ _ s => s) (𝐐).X (𝐐).X (𝐰𝐬) (𝐰𝐬) (𝐜𝐮) (𝐜𝐮)
      (fun _ _ _ _ _ s => s) [] [] (𝐒𝐒) Kc.fillL Kc.fillR 1 [] Kc.fillL Kc.fillR 0 0 0 0 0 0 0 0 1 [] := .root
  obtain ⟨tbE, tbE', obE, obE', σE, hrE⟩ := pairReach_ctxHole hH hHO hr₀
  have hSE := srcIn_reach (special := chainOrIsland (𝐢𝐬𝐥)) hSiteT h₀ hrE
  have hVE := varsInv_reach hSiteT h₀ hrE
  have hsrcs : (pairSites (𝐐).X (𝐰𝐬) (SpecL (𝐋𝐭)) (chainOrIsland (𝐢𝐬𝐥)) Kc.fillL Kc.fillR).1 = 𝐬𝐫𝐜𝐬 := by
    rw [hKL, hKR]; try rfl
  erw [hsrcs] at hSE
  simp only [PlusCatalogue.wrapOcc] at hSE hVE
  rw [readsAt_eq_legChain, readsAt_eq_legChain] at hSE hVE
  obtain ⟨hka, hkb⟩ := fixed_kept_src lg _ k U V _ hVE hSE
  have hSep : ∀ (i₁ i₂ v : ℕ), (𝐬𝐫𝐜𝐬)[i₁]? = some (some v) → (𝐬𝐫𝐜𝐬)[i₂]? = some (some v) → i₁ = i₂ :=
    fun i₁ i₂ v h1 h2 => (sitesSeparate_siteFrom (𝐐).X (𝐰𝐬) (𝐋𝐭) (kitForced X (routeBlocks X) (routeBanks X))
      ((𝐐).code (1 : (plusTDatum X (routeTyping X) (concExtra X)).Perms)) (𝐃𝐩) (𝐞𝐯)).2 i₁ i₂ v h1 h2
  have hAE := kit_added_ends X Cp.tagPeriod hinv hplus hcl Kc hKL hKR hHO
  have hlce : leafCount ((𝐂𝐚).wrapOcc r.program lg k U V) = (U.length + 1) + 1 + (V.length + 1) := by
    simp only [PlusCatalogue.wrapOcc, leafCount, hlc1, hlc2]
    omega
  -- the added private variables at the hole
  have hFA : ∀ j, (𝐬𝐫𝐜𝐬)[j]? = some none → (∃ z, (z, j) ∈ varLetters Kc.fillR 0 0) →
      oE ≤ (Record.bwdLegLetter (𝐂𝐚) (𝐫𝐤) r (addedRank (𝐬𝐫𝐜𝐬) j)).1 →
      (Record.bwdLegLetter (𝐂𝐚) (𝐫𝐤) r (addedRank (𝐬𝐫𝐜𝐬) j)).1 < oE + leafCount ((𝐂𝐚).wrapOcc r.program lg k U V) →
      ∃ jl, jl < V.length ∧
        Record.bwdLegLetter (𝐂𝐚) (𝐫𝐤) r (addedRank (𝐬𝐫𝐜𝐬) j) = (oE + (U.length + 1) + 1 + jl, 0) ∧
        ((oE' + (U.length + 1) + 1, V.length + jl), j) ∈ varLetters Kc.fillR 0 0 := by
    intro j hj hjz h1 h2
    have hj' : (pairSites (𝐐).X (𝐰𝐬) (SpecL (𝐋𝐭)) (chainOrIsland (𝐢𝐬𝐥)) Kc.fillL Kc.fillR).1[j]? = some none := by
      erw [hsrcs]; exact hj
    obtain ⟨-, e₂, e₂', vbE₂, vbE₂', ρE₂, oE₂, oE₂', hH₂, hb1, hb2, -, -, hcase⟩ := hAE j hjz hj'
    erw [hsrcs] at hb1 hb2 hcase
    obtain ⟨-, he₂', -, -, -, ho₂, ho₂'⟩ := ctxHole_unique hH hH₂ h1 h2 hb1 hb2
    rcases hcase with ⟨ii, t, s, g, k', jl, -, -, -, hE₂', hjl, -, -, -, hbl, hmem⟩ |
      ⟨⟨_, _, _, _, _, _, -, -, ⟨c, c', hc'⟩, -⟩, -⟩
    · rw [he₂'] at hE₂'
      simp only [CExpr.comp.injEq, CExpr.select.injEq] at hE₂'
      obtain ⟨hR, -, hS⟩ := hE₂'
      have hlU : ((𝐂𝐚).flatW (legWord r.program s)).length = U.length := by
        have := congrArg leafCount hR
        rw [hlc1, readsAt_eq_legChain, leafCount_legChain _ _ (fun o a => leafCount_stdLegS (𝐂𝐚) _ _ _ _ _ _ _) rfl]
          at this
        omega
      have hlV : ((𝐂𝐚).flatW (legWord r.program g)).length = V.length := by
        have := congrArg List.length hS
        simp only [List.length_map] at this
        omega
      rw [ho₂, hlU] at hbl
      rw [ho₂', hlU, hlV] at hmem
      erw [hsrcs] at hbl
      exact ⟨jl, by omega, hbl, hmem⟩
    · rw [he₂'] at hc'; cases hc'
  have hlcU : leafCount ((𝐂𝐚).readsAt r.program lg 0 U) = U.length + 1 := hlc1
  refine hsegS_fixed_added_at (𝐂𝐚) (privLetterOf_eq X (routeBlocks X) (routeBanks X)) hM (plusAct_laws X).2.1
    (𝐬𝐫𝐜𝐬) (Record.bwdLegLetter (𝐂𝐚) (𝐫𝐤) r) (addedRank (𝐬𝐫𝐜𝐬)) (bwdLegLetter_snd (𝐂𝐚) (𝐫𝐤) r) lg k U V
    (V.map (𝐐).X.letterOf) hH (fun o a ha => (hlegOne o a (hUl a ha)).1) (fun o a ha => (hlegOne o a (hUl a ha)).2) hu0
    (fun o a ha => (hlegOne o a (hVl a ha)).1) hemp hemp' ?_ ?_ ?_
  · -- the source legs and the coupon are no legs read backwards of added variables
    intro y h1 h2 j hj hjz hy
    obtain ⟨jl, -, hb, -⟩ := hFA j hj hjz (by rw [← hy]; exact h1) (by rw [← hy, hlce]; omega)
    rw [hb] at hy
    rw [hy] at h2
    simp only at h2
    omega
  · -- the readers of the source legs
    intro j a b ha hb v hv
    have hj := (List.getElem?_eq_some_iff.mp ha).1
    have hloc := varLetters_local hE1.posAt _ v hv (by simp) (by simp only; erw [hlce]; omega)
    simp only [PlusCatalogue.wrapOcc, varLetters, List.mem_append] at hloc
    have hR1v : ((oE + j, 1), v) ∈ varLetters ((𝐂𝐚).readsAt r.program lg 0 U) vbE oE := by
      rcases hloc with h | h | h
      · exact h
      · simp [varLetters] at h
      · have := varLetters_bounds_gen _ _ _ _ _ h; simp only [leafCount] at this; erw [hlcU] at this; omega
    obtain ⟨o', hfl, hxo, hvo⟩ := legChain_reader_inv hR1 vbE oE _ v hR1v
    simp only [Prod.mk.injEq, add_right_inj, and_true] at hxo
    subst hxo
    have hw : ((chainFlags ((𝐂𝐚).readsAt r.program lg 0 U)).take j).count true <
        nVars ((𝐂𝐚).readsAt r.program lg 0 U) := by
      rw [nVars_legChainOne hR1]; exact count_take_lt_of_getD hfl
    have hsJ := hka _ (by rw [← readsAt_eq_legChain]; exact hw)
    obtain rfl := hvo
    rw [show vbE + _ = _ + vbE from Nat.add_comm _ _, privVarOf_eq_of_unique hsJ (fun i hi => hSep i _ _ hi hsJ)]
    refine hH.varLetters_fillR _ ?_
    simp only [varLetters, List.mem_append]
    exact Or.inl (legChain_reader hR1 j vbE' oE' hfl)
  · -- the readers of the target legs and the added variables
    intro j z' hz'
    have hrt : runTgt (𝐰𝐬𝐩) (CExpr.comp ((𝐂𝐚).readsAt r.program lg 0 U)
        (.comp (.occ k) (.select (V.map (𝐐).X.letterOf)))) oE' =
        (List.range V.length).map fun j => ((oE' + (U.length + 1) + 1, V.length + j), false) := by
      simp [runTgt, hlcU, leafCount]
    simp only [holeBnd, hrt] at hz'
    have hjV : j < V.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by simp; omega)] at hz'
      simp at hz'
    have hz'e : z' = (oE' + (U.length + 1) + 1, V.length + j) := by
      rw [List.getElem?_map, List.getElem?_range hjV] at hz'
      simp only [Option.map_some, Option.some.injEq] at hz'
      exact hz'.symm
    subst hz'e
    have hno : nVars (CExpr.occ (S := (𝐐).R.signature) k) = 1 := rfl
    have hlo : leafCount (CExpr.occ (S := (𝐐).R.signature) k) = 1 := rfl
    refine ⟨fun v hv => ?_, fun j' hj' hjz' hb => ?_⟩
    · have hloc := varLetters_local hE1.posAt _ v hv (by simp only; omega) (by simp only; erw [hlce]; omega)
      simp only [PlusCatalogue.wrapOcc, varLetters, List.mem_append] at hloc
      have hR2v : ((oE + (U.length + 1) + 1 + j, 1), v) ∈ varLetters ((𝐂𝐚).readsAt r.program lg U.length V)
          (vbE + nVars ((𝐂𝐚).readsAt r.program lg 0 U) + nVars (CExpr.occ (S := (𝐐).R.signature) k))
          (oE + leafCount ((𝐂𝐚).readsAt r.program lg 0 U) + leafCount (CExpr.occ (S := (𝐐).R.signature) k)) := by
        rcases hloc with h | h | h
        · have := varLetters_bounds_gen _ _ _ _ _ h; erw [hlcU] at this; omega
        · simp [varLetters] at h
        · exact h
      obtain ⟨o', hfl, hxo, hvo⟩ := legChain_reader_inv hR2 _ _ _ v hR2v
      have ho' : o' = j := by
        simp only [Prod.mk.injEq, and_true, hlcU, hlo] at hxo; omega
      subst ho'
      have hcs := chainSrc_getElem_of_flag _ o' hfl
      have hsJ := hkb o' _ (by rw [← readsAt_eq_legChain]; exact hcs)
      rw [← readsAt_eq_legChain] at hsJ
      have hv' : ((chainFlags ((𝐂𝐚).readsAt r.program lg U.length V)).take o').count true +
          (vbE + nVars ((𝐂𝐚).readsAt r.program lg 0 U) + 1) = v := by
        rw [hvo, hno]; omega
      rw [hv'] at hsJ
      rw [privVarOf_eq_of_unique hsJ (fun i hi => hSep i _ _ hi hsJ)]
      refine hH.varLetters_fillR _ ?_
      simp only [varLetters, List.mem_append, List.mem_map, List.mem_range, List.length_map]
      refine Or.inr (Or.inr ⟨o', hjV, ?_⟩)
      erw [hlcU, hlo, hno]
      try rfl
    · obtain ⟨jl, -, hbl, hmem⟩ := hFA j' hj' hjz' (by rw [← hb]; simp only; omega)
        (by rw [← hb]; simp only; erw [hlce]; omega)
      rw [← hb] at hbl
      simp only [Prod.mk.injEq, and_true] at hbl
      have hjj : jl = j := by omega
      rw [hjj] at hmem
      exact hmem


set_option maxHeartbeats 8000000 in
/-- **Chains inside a hole from a letter of the hole are chains with share steps of the evaluation expression from a
corresponding start of the readers and of the legs read backwards** at a closed record of the run, at the route kit
(Lemmas 14.46 and 14.47; the hypothesis `hsegS` of `letterChain_splice_start`): every
hole of a matched context of `D⁺` and its evaluation expression whose holes are the blocks of special nodes is the
expansion and the evaluation of a special node (`privStripSite_ctxHole`); at a detached node by
`route_hsegSDetached`, at a fixed node by `route_hsegSFixed`. -/
theorem route_hsegS {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (ws : WordProgram) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (hwsE : ws = 𝐰𝐬𝐩)
    (couponOutL : Equiv.Perm 𝐕 → Fin (𝐐).R.signature.coupons → (plusTDatum X 𝐑 𝐱).Perms → TSel (𝐐).R.readerCount →
      TSel (𝐐).R.readerCount) (carries : Fin (𝐐).R.signature.coupons → Bool)
    (dflt : Fin 𝐝) (yP w : List (Fin 𝐝)) (hyl : yP.length = nVars (𝐃𝐩)) (hForced : ForcedOK (𝐬𝐫𝐜𝐬𝐅) yP)
    (hEv : (CExpr.expandVars (𝐗) ws (𝐞𝐯)).isSome)
    {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → Equiv.Perm 𝐕 → List (Fin 𝐝) → TSel (𝐐).R.readerCount →
      TSel (𝐐).R.readerCount} {tt tt' : List (Fin 𝐝)} {σ : TSel (𝐐).R.readerCount}
    (Kc : SiteCtx (𝐐).R.signature) (hKL : Kc.fillL = 𝐃𝐩) (hKR : Kc.fillR = 𝐞𝐯) (hHO : Kc.HolesOK (𝐒𝐒))
    (hStrip : Record.StripSiteCtx (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r Kc)
    (hM : CtxMatch (concTL X) (concReaders X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) couponOutL carries (𝐐).X (𝐗) (𝐰𝐬) ws (𝐜𝐮) (𝐜𝐮)
      tabF tabF' yP (𝐲𝐩) tt tt' Kc 0 0 0 0 1 σ) :
    ∀ (e e' : CExpr (𝐐).R.signature) (vbE vbE' : ℕ) (ρE : Equiv.Perm 𝐕) (oE oE' : ℕ),
      CtxHole (concTL X) (𝐐).X (𝐰𝐬) Kc 0 0 1 0 0 e e' vbE vbE' ρE oE oE' →
      ∀ (u : ℕ × ℕ) (bv : Bool) (jv : ℕ) (v v' : ℕ × ℕ) (s : List (FlowStep × Bool)),
      oE ≤ u.1 → u.1 < oE + leafCount e → holeBnd (𝐰𝐬) e oE bv jv = some v → holeBnd ws e' oE' bv jv = some v' →
      LetterChainIn (ws := (𝐰𝐬)) (passes := (plusPasses (𝐰𝐬))) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) Kc.fillL
        u s v →
      ∃ u' s', 𝐒𝐂 u u' ∧ LetterChainS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) Kc.fillR u' s' v' ∧
        (holeCorr (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐗) ws ρE e' vbE' (𝐲𝐩) bv jv)⁻¹ *
            chainTransportS (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (inPC (concTL X) (𝐗) ws) (outPC (concTL X) (𝐗) ws) (𝐗) ws 1
              Kc.fillR (𝐲𝐩) s' =
          (holeCorr (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐐).X (𝐰𝐬) ρE e vbE yP bv jv)⁻¹ *
            chainTransport (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (inPC (concTL X) (𝐐).X (𝐰𝐬)) (outPC (concTL X) (𝐐).X (𝐰𝐬))
              (𝐐).X (𝐰𝐬) 1 Kc.fillL yP s := by
  intro e e' vbE vbE' ρE oE oE' hH
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, -, -, -⟩ := H.concrete.pieces.outcome_spec h
  have hsQ := plusRoot_outcome X Cp.tagPeriod hinv hplus hcl
  obtain ⟨i, hsi, hp, hq, -⟩ := privStripSite_ctxHole (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) (coreStripL (𝐤)) r
    (evalRoot_outcome X Cp.tagPeriod hinv hplus hcl) hsQ hStrip hH
  rcases spec_cases (r := r) rfl hsi with ⟨tD, wD, hx⟩ | ⟨tD, sD, gD, hx⟩ | ⟨tD, sD, gD, hx⟩
  · rw [hx] at hp hq
    exact route_hsegSDetached X H ws h hwsE couponOutL carries dflt yP w hyl hForced hEv Kc hKL hKR hHO hM e e'
      vbE vbE' ρE oE oE' hH i tD wD hx hp hq
  · exact route_hsegSFixed X H ws h hwsE couponOutL carries dflt yP w Kc hKL hKR hHO hM e e' vbE vbE' ρE oE oE' hH
      i tD sD gD (Or.inl hx) hp hq
  · exact route_hsegSFixed X H ws h hwsE couponOutL carries dflt yP w Kc hKL hKR hHO hM e e' vbE vbE' ρE oE oE' hH
      i tD sD gD (Or.inr hx) hp hq

/-- **The relation of the starts of the holes** (the hypothesis `hpend` of `privRoot_hO_route_leafValues`;
Lemmas 14.46 and 14.47; Lemma 14.37): at a closed record of the run, at the route kit, along every
matched context of `D⁺` and its evaluation expression whose holes are its sites, the corresponding starts of the readers
and of the legs read backwards (`addedStartCorr`) splice the chains inside every hole (`route_hsegS`) and take every
reader inside a hole to a reader of its private copy (`addedStartCorr_hhole`). -/
theorem route_hpend_starts {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (ws : WordProgram) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root)) (hwsE : ws = 𝐰𝐬𝐩)
    (couponOutL : Equiv.Perm 𝐕 → Fin (𝐐).R.signature.coupons → (plusTDatum X 𝐑 𝐱).Perms → TSel (𝐐).R.readerCount →
      TSel (𝐐).R.readerCount) (carries : Fin (𝐐).R.signature.coupons → Bool)
    (dflt : Fin 𝐝) (yP w : List (Fin 𝐝)) (hyl : yP.length = nVars (𝐃𝐩)) (hForced : ForcedOK (𝐬𝐫𝐜𝐬𝐅) yP)
    (hEv : (CExpr.expandVars (𝐗) ws (𝐞𝐯)).isSome)
    {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → Equiv.Perm 𝐕 → List (Fin 𝐝) → TSel (𝐐).R.readerCount →
      TSel (𝐐).R.readerCount} {tt tt' : List (Fin 𝐝)} {σ : TSel (𝐐).R.readerCount} :
    ∀ Kc : SiteCtx (𝐐).R.signature, Kc.fillL = 𝐃𝐩 → Kc.fillR = 𝐞𝐯 → Kc.HolesOK (𝐒𝐒) →
      Record.StripSiteCtx (𝐂𝐚) (𝐄) (𝐫𝐤) (𝐬𝐭) r Kc →
      CtxMatch (concTL X) (concReaders X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) couponOutL carries (𝐐).X (𝐗) (𝐰𝐬) ws (𝐜𝐮) (𝐜𝐮)
          tabF tabF' yP (𝐲𝐩) tt tt' Kc 0 0 0 0 1 σ →
        (∃ StartCorr : ℕ × ℕ → ℕ × ℕ → Prop, (∀ (e e' : CExpr (𝐐).R.signature) (vbE vbE' : ℕ) (ρE : Equiv.Perm 𝐕) (oE oE' : ℕ),
          CtxHole (concTL X) (𝐐).X (𝐰𝐬) Kc 0 0 1 0 0 e e' vbE vbE' ρE oE oE' →
          ∀ (u : ℕ × ℕ) (bv : Bool) (jv : ℕ) (v v' : ℕ × ℕ) (s : List (FlowStep × Bool)),
            oE ≤ u.1 → u.1 < oE + leafCount e → holeBnd (𝐰𝐬) e oE bv jv = some v → holeBnd ws e' oE' bv jv = some v' →
            LetterChainIn (ws := (𝐰𝐬)) (passes := (plusPasses (𝐰𝐬))) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) Kc.fillL u s v →
            ∃ u' s', StartCorr u u' ∧ LetterChainS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) Kc.fillR u' s' v' ∧
              (holeCorr (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐗) ws ρE e' vbE' (𝐲𝐩) bv jv)⁻¹ *
                  chainTransportS (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (inPC (concTL X) (𝐗) ws) (outPC (concTL X) (𝐗) ws) (𝐗) ws 1 Kc.fillR (𝐲𝐩) s' =
                (holeCorr (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (𝐐).X (𝐰𝐬) ρE e vbE yP bv jv)⁻¹ *
                  chainTransport (concTL X) (𝐜𝐨𝐝𝐞) (plusAct X 𝐑 𝐱) (inPC (concTL X) (𝐐).X (𝐰𝐬)) (outPC (concTL X) (𝐐).X (𝐰𝐬)) (𝐐).X (𝐰𝐬) 1 Kc.fillL yP s) ∧ (∀ (x₀ : ℕ × ℕ) (v : ℕ), (x₀, v) ∈ varLetters Kc.fillL 0 0 →
          ∀ (e e' : CExpr (𝐐).R.signature) (vbE vbE' : ℕ) (ρE : Equiv.Perm 𝐕) (oE oE' : ℕ),
          CtxHole (concTL X) (𝐐).X (𝐰𝐬) Kc 0 0 1 0 0 e e' vbE vbE' ρE oE oE' → oE ≤ x₀.1 → x₀.1 < oE + leafCount e →
          ∀ u', StartCorr x₀ u' → (u', Record.privVarOf (𝐬𝐫𝐜𝐬) v) ∈ varLetters Kc.fillR 0 0)) := by
  intro Kc hKL hKR hHO hStrip hM
  exact ⟨𝐒𝐂, route_hsegS X H ws h hwsE couponOutL carries dflt yP w hyl hForced hEv Kc hKL hKR hHO hStrip hM,
    addedStartCorr_hhole (T := concTL X) (X := (𝐐).X) (ws := 𝐰𝐬) Kc (𝐬𝐫𝐜𝐬) (Record.bwdLegLetter (𝐂𝐚) (𝐫𝐤) r)
      (addedRank (𝐬𝐫𝐜𝐬)) 1⟩

end Kit

end SymPlGH.Paper.Section14Record
