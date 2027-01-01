module

public import SymPlGH.Even.Direct.DenRouteWire
public import SymPlGH.Even.Direct.DenNodeRuns
public import SymPlGH.Even.Direct.DenCapMid
public import SymPlGH.Even.Direct.RouteStrip.RouteStripPremises
public import SymPlGH.Even.Direct.Route.RouteBlocksAligned
public import SymPlGH.Util.InstantiatedTerm

/-!
# The lifts of the walk of an entry of the route along the merged values

Lemma 14.37, at the typed datum of Lemma 13.25. At a key without rails the merged value of
an entry over the compressed program and the merged value over the replay program read the same letters: both are the
compact value placed after a program (`routeMerged_free`, `mergedOracle_railFree_compact`,
`decoSelLetters_append_shiftRefs`; `letters_routeMerged_free`). So wherever the lifts of the turn coordinates follow
the merged table (`RouteNodeLifts`), they run along the letters of the merged value at every word node other than an
island leaf (`routeWalk_runsM`, the premise `hrunM`), and along those of the split value wherever the split keeps the
letters (`routeWalk_runsN`, the premise `hrunN`): at the kinds `0` and `3` always, at the read cups and caps by the
letter fit of the split. The lifts follow the merged table at the expression of an entry (`routeWalk_nodeLifts`).
The replay values are typed at the lifts of the walk when the table of the replay is
typed at the lifts of the replay (`routeWalk_tyR`, the premises `htyR` and `htyC`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph
open PlanarCounting.Statement (ExactFieldPresentation)

section Letters

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **At a key without rails the merged value of an entry over the compressed program reads the letters of the merged
value over the replay program**: both are the compact value placed after a program. -/
theorem letters_routeMerged_free (lo : Letter → Fin R₀.letters) (S : SharedPositions R₀) (Pc P₀ : DecoProgram)
    (tab : List (ℕ × ℕ)) (rail : Letter → Bool) (origs : List (ℕ × List (KeyPiece R₀)))
    (hbase : S.words[0]? = some .one) {off : ℕ}
    (hr : (((moveOrigins tab origs).lookup off).getD []).any (pieceHasRail (compactProg S Pc) rail) = false)
    {G : Type} (dv : ℕ → G) :
    decoSelLetters lo (compactProg S Pc) ((((routeMerged S Pc tab rail S.turns origs).1).lookup off).getD (.lit [])) =
      decoSelLetters lo (compactProg S P₀) ((((S.turns.lookup off).getD (.lit [])).shiftRefs P₀.length).map dv) := by
  rw [← decoSelLetters_map (compactProg S Pc)
      (groupWordValue (routeMerged S Pc tab rail S.turns origs).2 fun _ => (1 : Unit)),
    routeMerged_free S Pc tab rail origs hbase hr, decoSelLetters_map, decoSelLetters_map]
  unfold compactProg
  rw [decoSelLetters_append_shiftRefs, decoSelLetters_append_shiftRefs]

end Letters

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

/-- **The lifts of the walk of an entry of the route run along the letters of the merged value** at every key without
rails of a word node other than an island leaf (Lemma 13.25; the premise `hrunM`), when the lifts of the turn
coordinates follow the merged table (`RouteNodeLifts`): `runsAlong_of_routeNodeLifts`, the merged value over the
compressed program reading the letters of the merged value over the replay program (`letters_routeMerged_free`). -/
theorem routeWalk_runsM {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    (ss : List CEnd) (rd : ℕ → ℕ → List (ℕ × ℕ)) {d : ℕ} (code : (𝐓).Perms ↪ Fin d)
    (letterCup : ∀ a : Letter,
      OExpr (𝐓₀).signature [] [(routeEx X).letterOf a, (routeEx X).letterOf (dualLetter a)])
    (Y : List (Fin d)) (val : ℕ → (𝐓).Perms) (isLeaf : ℕ → Bool)
    (hnl : inst% WordNodesFit 𝐋 (routeEx X) (eraseDecorated PF) (RouteNodeLifts 𝐋 (routeEx X) (eraseDecorated PF) WPW PF
      (routeMerged CRB PCW PHI (routeRail X) (CRB).turns OT).1 val isLeaf) 1 CF 0)
    {k : ℕ} {J : CExpr (𝐓₀).signature} (hJ : inst% CutGraph.WordNodeAt CF k J) (hleaf : leafFlagOf isLeaf J = false)
    (hrf : inst% ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = false) :
    inst% RunsAlong 𝐋 ((LIW).getD k []) (decoSelLetters (routeEx X).letterOf (compactProg CRB PZ) (MM k)) := by
  have h := runsAlong_of_routeNodeLifts 𝐋 (routeEx X) (eraseDecorated PF) WPW PF _ val isLeaf CF hnl hJ hleaf
  have hr := railFree_moveOrigins CRB PHI (routeRail X) OT
    (routeDen_moved X hT hprobes typed hlabels hLC hpos hS k) hrf
  rw [letters_routeMerged_free (routeEx X).letterOf CRB PCW PZ PHI (routeRail X) OT (build_words_zero _) hr PVW,
    ← mergedOracle_railFree_compact CRB PZ PVW (routeRail X) ORG k hrf] at h
  exact h

/-- **The lifts of the walk of an entry of the route run along the letters of the split merged value** at every key
without rails of a word node other than an island leaf (Lemma 13.25; the premise `hrunN`), when they follow the merged
table and the split keeps the letters at the read cups and caps: the split at the kinds `0` and `3` keeps the letters
of a value along one path (`normAt_of_ne`, `expandM_stripNorm`), so `routeWalk_runsM` applies. -/
theorem routeWalk_runsN {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    (ss : List CEnd) (rd : ℕ → ℕ → List (ℕ × ℕ)) {d : ℕ} (code : (𝐓).Perms ↪ Fin d)
    (letterCup : ∀ a : Letter,
      OExpr (𝐓₀).signature [] [(routeEx X).letterOf a, (routeEx X).letterOf (dualLetter a)])
    (Y : List (Fin d)) (val : ℕ → (𝐓).Perms) (isLeaf : ℕ → Bool)
    (hnl : inst% WordNodesFit 𝐋 (routeEx X) (eraseDecorated PF) (RouteNodeLifts 𝐋 (routeEx X) (eraseDecorated PF) WPW PF
      (routeMerged CRB PCW PHI (routeRail X) (CRB).turns OT).1 val isLeaf) 1 CF 0)
    {k : ℕ} {J : CExpr (𝐓₀).signature} (hJ : inst% CutGraph.WordNodeAt CF k J) (hleaf : leafFlagOf isLeaf J = false)
    (hrf : inst% ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = false)
    (hlet : inst% (KD).getD k 0 = 1 ∨ (KD).getD k 0 = 2 →
      decoSelLetters (routeEx X).letterOf (compactProg CRB PZ) (MO k) =
        decoSelLetters (routeEx X).letterOf (compactProg CRB PZ) (MM k)) :
    inst% RunsAlong 𝐋 ((LIW).getD k []) (decoSelLetters (routeEx X).letterOf (compactProg CRB PZ) (MO k)) := by
  have hM := routeWalk_runsM X hT hprobes typed hlabels hLC hpos hS TP ss rd code letterCup Y val isLeaf hnl hJ
    hleaf hrf
  by_cases h12 : (KD).getD k 0 = 1 ∨ (KD).getD k 0 = 2
  · rw [hlet h12]
    exact hM
  · simp only [not_or] at h12
    by_cases h3 : (KD).getD k 0 = 3
    · have hpM : PathTerm (MM k) :=
        routeDen_pathKinds X hT hprobes typed hlabels hLC hpos TP ss rd PHI PVW k hrf (Or.inr (Or.inr h3))
      rw [h3, normAt_strip, decoSelLetters_eq_expandM _ (routeEx X).letterOf _ (stripNorm_pathTerm _ hpM),
        expandM_stripNorm _ _ hpM, ← decoSelLetters_eq_expandM _ (routeEx X).letterOf _ hpM]
      exact hM
    · rw [normAt_of_ne _ h12.1 h12.2 h3]
      exact hM

end Route

end SymPlGH.Record.Direct
