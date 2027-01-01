module

public import SymPlGH.Even.Direct.DenCapRuns
public import SymPlGH.Even.Direct.DenMidLetters
public import SymPlGH.Even.Direct.Route.RouteMidSpellRoute
public import SymPlGH.Util.InstantiatedTerm

/-!
# The split merged values of the walk of an entry of the route at the read cups and caps

Lemmas 14.22, 14.23 and 14.37 (decision of the split at the letter midpoint), at the typed datum of
Lemma 13.25. At a read cup, and at a read cap, of the expression of an entry whose key carries no rail,
the merged value over the replay program split at its letter midpoint reads the letters of the merged value
(`routeWalk_hlet`, the premise `hlet` of `routeWalk_runsN`). Over the compressed program the midpoint keys spell the
port word at every read cup and at every read cap off the rails, so the split keeps the letters there
(`routeMidSpell_route`); a cap with a rail in its port word reads no turn slot, so its merged value has no letters
(`routeWalk_letterFit_route`). The merged value over the replay program is the same compact value placed after
another program, along one path, with the same letters and an aligned midpoint, so its split reads the same letters
(`decoSelLetters_cupNorm_congr`, `decoSelLetters_capNorm_congr`, `decoSelLetters_capNorm_nil`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐟" => rangeSection (routeLetters X).K
local notation "𝐜" => starRingEnd (routeLetters X).K.K
local notation "𝐓" => (routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
local notation "𝐓₀" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
local notation "𝐋" => routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))
local notation "𝐡𝐫" => routeTD_readerCount_lifted X (routeTyping X) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)
local notation "𝔞" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
local notation "𝐆" => (𝐓).Perms ⋊[actHom (routeSlotTwistR X).act (routeSlotTwistR X).mul]
  Equiv.Perm (ClassVariant D DL DR C)
local notation "TT" => routeTable X (routeTyping X)
local notation "TLab" => (routeTable X (routeTyping X)).transportLabel
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
local notation "LO" => (routeTableSide X).NT.listOne
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
local notation "FK" =>
  finalKt (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) (respellState p)
local notation "DFW" =>
  decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) (respellState p)
local notation "OT" => (FK).2.2.1.map fun t => (t.1, originPieces (routeEx X) (routeTableSide X).NT (routeDeco X p)
  hpos TLab CO (routeRail X) (respellState p) t.2)
local notation "CRB" =>
  (cutReadsOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) LO TS (respellState p)
    TP ss rd).build
local notation "PZ" => (routeDeco X p).prog (respellState p)
local notation "PCW" => compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts
local notation "PHI" =>
  phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts
local notation "PF" => compactProg CRB PCW
local notation "CF" => routeExpr (DFW).1 PHI
local notation "CR" => compressReplayC (routeEx X) (routeTableSide X).NT TT (routeDeco X p).progOf
  (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p)) (respellState p)
local notation "WR" => (routeDeco X p).words (respellState p)
local notation "KD" => wordKinds (routeStripL X) TLab CF
local notation "LW" => liftLeaf 𝐋 code (EvenProg.outPC 𝐋 (routeEx X) (eraseDecorated PF)) CF Y
local notation "LR" => liftLeaf 𝐋 code (EvenProg.outPC 𝐋 (routeEx X) WR) CR Y
local notation "PVW" => pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (CRB).words LW
local notation "STW" => routeStart 𝐋 (routeEx X) (eraseDecorated PF) CF mk (labelDefault (routeEx X) PF)
local notation "WPW" => turnCoords (routeEx X) letterCup (eraseDecorated PF)
local notation "LIW" =>
  slotLiftsC 𝐋 (routeEx X) (eraseDecorated PF) WPW (EvenProg.outPC 𝐋 (routeEx X) (eraseDecorated PF)) 1 CF
local notation "LIR" =>
  slotLiftsC 𝐋 (routeEx X) WR (turnCoords (routeEx X) letterCup WR) (EvenProg.outPC 𝐋 (routeEx X) WR) 1 CR
local notation "ORG" => fun o => ((OT).lookup o).getD []
local notation "RV" => fun k => ((Tm.lookup k).getD (.lit [])).map pvO
local notation "MO" k:max => normAt (compactProg CRB PZ).len ((KD).getD k 0)
  (mergedOracle (compactProg CRB PZ) PVW (routeRail X) ((CRB).turns.map fun t => (t.1, t.2.shiftRefs (PZ).length))
    ORG k)

local notation "MM" k:max => mergedOracle (compactProg CRB PZ) PVW (routeRail X)
  ((CRB).turns.map fun t => (t.1, t.2.shiftRefs (PZ).length)) ORG k
local notation "TAU" k:max => (((CRB).turns.lookup k).getD (.lit []))
local notation "AW" => decoAlg (typedDecoProgram 𝐋 (routeEx X).letterOf tl PF)
  (rwDT (routeTD X (routeTyping X)) 𝐟 𝐜 (routePerm X) (routeDatumAt X (routeTyping X))
    (routeTwist X (routeTyping X)) 𝔞 (𝐓₀).readerCount 𝐡𝐫 code (routeEx X) loT un hcount (routeSlotTwistR X)
    PF CF mk (CRB).words D₀ Y)
local notation "OW" => rwOr (routeTD X (routeTyping X)) 𝐟 𝐜 (routePerm X) (routeDatumAt X (routeTyping X))
  (routeTwist X (routeTyping X)) 𝔞 (𝐓₀).readerCount 𝐡𝐫 code (routeEx X) 𝐡𝐫 (routeSlotTwistR X) PF CF
  (normTurns (PF).len KD (routeMerged CRB PCW PHI (routeRail X) (CRB).turns OT).1)
  (routeMerged CRB PCW PHI (routeRail X) (CRB).turns OT).2 WPW Y
local notation "AZ" => decoAlg (typedDecoProgram 𝐋 (routeEx X).letterOf tl PZ)
  (tdReading (D₀ Y) loT un hcount (fun h => (PVW h).left) PZ 𝔞 κ₀)
local notation "OZ" => tdOracleL 𝐋 (routeEx X).letterOf 𝐡𝐫 PZ (tableOracle Tm fun m => (pvO m).left) LIR
local notation "LeafR" =>
  leafOfCore (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)

/-- **At a read cup or a read cap without rails the split merged value of the walk of an entry of the route reads the
letters of the merged value** (Lemmas 14.22, 14.23 and 14.37; Lemma 13.25; the premise `hlet` of `routeWalk_runsN`): the
split over the compressed program keeps the letters at the read cups and at the read caps off the rails
(`routeMidSpell_route`), a cap with a rail in its port word has a merged value without letters
(`routeWalk_letterFit_route`, `readSlots_wordCapAt_rail`), and the merged value over the replay program, along one path
(`routeDen_pathKinds`) with the same letters (`letters_routeMerged_free`) and an aligned midpoint
(`aligned_of_routeMerged_free`, `aligned_shiftRefs_map`), splits to the same letters. -/
theorem routeWalk_hlet {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd) {d : ℕ} (code : (𝐓).Perms ↪ Fin d)
    (Y : List (Fin d)) {k : ℕ} {J : CExpr (𝐓₀).signature} (hJ : inst% CutGraph.WordNodeAt CF k J)
    (hrf : inst% ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = false) :
    inst% (KD).getD k 0 = 1 ∨ (KD).getD k 0 = 2 →
      decoSelLetters (routeEx X).letterOf (compactProg CRB PZ) (MO k) =
        decoSelLetters (routeEx X).letterOf (compactProg CRB PZ) (MM k) := by
  intro h12
  have hdual : ∀ a, (routeEx X).letterOf (dualLetter a) = (𝐓₀).dual ((routeEx X).letterOf a) :=
    (routeDatumAt X (routeTyping X)).lo_dual_datum (f := 𝐟) (conj := 𝐜)
  have hlf := routeWalk_letterFit_route X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd (routeTL X) 1
  have hsp := routeMidSpell_route X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd (routeTL X) 1
    (routeMovedPieces_pure X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP ss rd) hlf
  obtain ⟨-, -, hQ⟩ := wordNodesFit_slotLifts_at (routeTL X) (routeEx X) (eraseDecorated PF)
    (turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated PF)) _ 1 CF 0 hsp k J hJ
  obtain ⟨-, -, hF⟩ := wordNodesFit_slotLifts_at (routeTL X) (routeEx X) (eraseDecorated PF)
    (turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated PF)) _ 1 CF 0 hlf k J hJ
  rw [Nat.zero_add] at hQ hF
  try simp only [and_assoc] at hQ
  obtain ⟨hpF, hmF, -, -, hcupF, hcapF⟩ := hQ
  have hr := railFree_moveOrigins CRB PHI (routeRail X) OT (routeDen_moved X hT hprobes typed hlabels hLC hpos hS k)
    hrf
  have hMk : (MM k) = ((TAU k).shiftRefs (PZ).length).map PVW := by
    have h := mergedOracle_railFree_compact CRB PZ PVW (routeRail X) ORG k hrf
    exact h
  have hlet : decoSelLetters (routeEx X).letterOf PF
      ((((routeMerged CRB PCW PHI (routeRail X) (CRB).turns OT).1).lookup k).getD (.lit [])) =
        decoSelLetters (routeEx X).letterOf (compactProg CRB PZ) (MM k) := by
    rw [hMk]
    have h := letters_routeMerged_free (routeEx X).letterOf CRB PCW PZ PHI (routeRail X) OT (build_words_zero _) hr PVW
    exact h
  have hpZ : PathTerm (MM k) := routeDen_pathKinds X hT hprobes typed hlabels hLC hpos TP ss rd PHI PVW k hrf
    (h12.elim Or.inl fun h => Or.inr (Or.inl h))
  have hmZ : ∀ hk : (wordKinds (routeStripL X) TLab J).getD 0 0 = 1 ∨ (wordKinds (routeStripL X) TLab J).getD 0 0 = 2,
      MidAligned (compactProg CRB PZ) (MM k) := by
    intro hk
    have hm : MidAligned (compactProg CRB PCW)
        ((((routeMerged CRB PCW PHI (routeRail X) (CRB).turns OT).1).lookup k).getD (.lit [])) := hmF hk
    have hmv := routeDen_moved X hT hprobes typed hlabels hLC hpos hS k
    have hc0 := aligned_of_routeMerged_free (P₀ := PZ) (Pc := PCW) (off := k) CRB PHI (routeRail X) OT
      (build_words_zero _) hmv hrf
    have hc := hc0 hm
    have h := aligned_shiftRefs_map (PZ).length (len_compactProg CRB PZ) PVW (TAU k) hc
    rw [hMk]
    exact h
  rcases h12 with h1 | h2
  · obtain ⟨q, hq⟩ := cup_of_wordKinds (routeStripL X) TLab CF k h1
    have hJq : J = .cup q := wordNodeAt_unique CF k hJ hq
    subst hJq
    have hk : (wordKinds (routeStripL X) TLab (.cup q : CExpr (𝐓₀).signature)).getD 0 0 = 1 := rfl
    rw [h1]
    show decoSelLetters (routeEx X).letterOf (compactProg CRB PZ) (cupNorm (compactProg CRB PZ).len (MM k)) = _
    exact (decoSelLetters_cupNorm_congr hdual hpZ (hmZ (Or.inl hk)) (hpF (by rw [hk]; decide)) (hmF (Or.inl hk))
      hlet.symm).trans ((hcupF q rfl).trans hlet)
  · obtain ⟨q, hq⟩ := cap_of_wordKinds (routeStripL X) TLab CF k h2
    have hJq : J = .cap q := wordNodeAt_unique CF k hJ hq
    subst hJq
    have hk : (wordKinds (routeStripL X) TLab (.cap q : CExpr (𝐓₀).signature)).getD 0 0 = 2 := rfl
    rw [h2]
    show decoSelLetters (routeEx X).letterOf (compactProg CRB PZ) (capNorm (compactProg CRB PZ).len (MM k)) = _
    by_cases hrw : railWord (routeRail X) (portWordAt (eraseDecorated PF) q) = false
    · exact (decoSelLetters_capNorm_congr hdual hpZ (hmZ (Or.inr hk)) (hpF (by rw [hk]; decide))
        (hmF (Or.inr hk)) hlet.symm).trans ((hcapF q rfl hrw).trans hlet)
    · have hrw' : railWord (routeRail X) (portWordAt (eraseDecorated PF) q) = true := by simpa using hrw
      have hnil : turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated PF) (.cap q) = [] := by
        rw [turnCoords_cap_of (X := routeEx X) (letterCup := routeLetterCup X) (ws := eraseDecorated PF)
          (e := wordCapAt (routeEx X).letterOf (routeLetterCap X) (routeRail X) (portWordAt (eraseDecorated PF) q))
          rfl]
        exact readSlots_wordCapAt_rail (R := 𝐓₀) (routeDatumAt X (routeTyping X)).lo
          ((routeDatumAt X (routeTyping X)).lo_dual_datum (f := 𝐟) (conj := 𝐜)) (routeRail X) _ hrw'
      have hfit := hF _ _ (rfl : CExpr.expandVars (routeEx X) (eraseDecorated PF) (.cap q) =
        some (⟨_, _, wordCapAt (routeEx X).letterOf (routeLetterCap X) (routeRail X)
          (portWordAt (eraseDecorated PF) q)⟩, []))
      rw [hnil] at hfit
      have hnilZ : decoSelLetters (routeEx X).letterOf (compactProg CRB PZ) (MM k) = [] :=
        hlet.symm.trans (List.forall₂_nil_left_iff.mp hfit)
      exact decoSelLetters_capNorm_nil hdual hpZ (hmZ (Or.inr hk)) hnilZ

end Route

end SymPlGH.Record.Direct
