module

public import SymPlGH.Even.Direct.DenRouteSplit
public import SymPlGH.Even.Direct.DenRouteMoved
public import SymPlGH.Even.Direct.DenRwOr
public import SymPlGH.Even.Direct.DenProducers
public import SymPlGH.Even.Direct.Route.RouteWordTabs
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Util.InstantiatedTerm

/-!
# The selected words of the walk of an entry of the route against its replay

Lemma 14.37, at the typed datum of Lemmas 13.25 and 14.37. The
typed oracle of the walk of an entry of the route, over the compressed program of the cut graph of its respelled final
state, selects at every key the word of the value of the replay read through the table `Tm` of the replay
(`routeWalk_den`): `den_rwOr_replay` at the decorated replay `𝒫`, the premises of its keys given by the facts of the
keys of the route (`routeDen_offKeys`, `routeDen_moved`, `routeDen_whole`, `routeDen_noRail`, `routeDen_slotsOff`,
`routeDen_slotsKinds`, `routeDen_pathTerm`), the leaves and the lifts of the walk those of the replay
(`routeWalk_liftLeaf`, `routeWalk_slotLifts`), the table of the replay reading the values of the instrumented
elimination at the leaves of the replay with the frames at `1` (`hTm`).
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

without_info_trees
local notation "𝐟" => rangeSection (routeLetters X).K
without_info_trees
local notation "𝐜" => starRingEnd (routeLetters X).K.K
without_info_trees
local notation "𝐓" => (routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
without_info_trees
local notation "𝐓₀" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
without_info_trees
local notation "𝐋" => routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))
without_info_trees
local notation "𝐡𝐫" => routeTD_readerCount_lifted X (routeTyping X) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)
without_info_trees
local notation "𝔞" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
without_info_trees
local notation "𝐆" => (𝐓).Perms ⋊[actHom (routeSlotTwistR X).act (routeSlotTwistR X).mul]
  Equiv.Perm (ClassVariant D DL DR C)
without_info_trees
local notation "TT" => routeTable X (routeTyping X)
without_info_trees
local notation "TLab" => (routeTable X (routeTyping X)).transportLabel
without_info_trees
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
without_info_trees
local notation "LO" => (routeTableSide X).NT.listOne
without_info_trees
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
without_info_trees
local notation "FK" =>
  finalKt (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) (respellState p)
without_info_trees
local notation "DFW" =>
  decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) (respellState p)
without_info_trees
local notation "OT" => (FK).2.2.1.map fun t => (t.1, originPieces (routeEx X) (routeTableSide X).NT (routeDeco X p)
  hpos TLab CO (routeRail X) (respellState p) t.2)
without_info_trees
local notation "CRB" =>
  (cutReadsOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) LO TS (respellState p)
    TP ss rd).build
without_info_trees
local notation "PZ" => (routeDeco X p).prog (respellState p)
without_info_trees
local notation "PCW" => compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts
without_info_trees
local notation "PHI" =>
  phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts
without_info_trees
local notation "PF" => compactProg CRB PCW
without_info_trees
local notation "CF" => routeExpr (DFW).1 PHI
without_info_trees
local notation "CR" => compressReplayC (routeEx X) (routeTableSide X).NT TT (routeDeco X p).progOf
  (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p)) (respellState p)
without_info_trees
local notation "WR" => (routeDeco X p).words (respellState p)
without_info_trees
local notation "KD" => wordKinds (routeStripL X) TLab CF
without_info_trees
local notation "LW" => liftLeaf 𝐋 code (EvenProg.outPC 𝐋 (routeEx X) (eraseDecorated PF)) CF Y
without_info_trees
local notation "LR" => liftLeaf 𝐋 code (EvenProg.outPC 𝐋 (routeEx X) WR) CR Y
without_info_trees
local notation "PVW" => pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (CRB).words LW
without_info_trees
local notation "STW" => routeStart 𝐋 (routeEx X) (eraseDecorated PF) CF mk (labelDefault (routeEx X) PF)
without_info_trees
local notation "WPW" => turnCoords (routeEx X) letterCup (eraseDecorated PF)
without_info_trees
local notation "LIW" =>
  slotLiftsC 𝐋 (routeEx X) (eraseDecorated PF) WPW (EvenProg.outPC 𝐋 (routeEx X) (eraseDecorated PF)) 1 CF
without_info_trees
local notation "LIR" =>
  slotLiftsC 𝐋 (routeEx X) WR (turnCoords (routeEx X) letterCup WR) (EvenProg.outPC 𝐋 (routeEx X) WR) 1 CR
without_info_trees
local notation "ORG" => fun o => ((OT).lookup o).getD []
without_info_trees
local notation "RV" => fun k => ((Tm.lookup k).getD (.lit [])).map pvO
without_info_trees
local notation "MO" k:max => normAt (compactProg CRB PZ).len ((KD).getD k 0)
  (mergedOracle (compactProg CRB PZ) PVW (routeRail X) ((CRB).turns.map fun t => (t.1, t.2.shiftRefs (PZ).length))
    ORG k)

/-- **The typed oracle of the walk of an entry of the route selects at every key the word of the replay**
Lemmas 13.25 and 14.37: `den_rwOr_replay` over the compressed program `PF` of the
cut graph of the respelled terminal state, against the decorated replay `𝒫` read through the table `Tm` of the replay
at the leaves and the lifts of the replay. The keys off the elimination, the moved stretches, the rail keys and the
slots are those of the route; the table reads the values of the instrumented elimination at the leaves of the replay
with the frames at `1` (`hTm`); at a read cap the split merged value reads the letter values of the merged value
(`hcap`); at a key without rails the lifts run along the letters of the split value or inside the references of the
split value and of the replay value (`hrunN`). -/
theorem routeWalk_den {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd)
    {d : ℕ} (code : (𝐓).Perms ↪ Fin d) (tl : Letter → Equiv.Perm (ClassVariant D DL DR C) → Letter)
    (loT : Letter → Fin (𝐓).letters) (un : Fin (𝐓).letters → Fin (𝐓₀).letters)
    (hcount : ∀ a, (𝐓₀).readerCount (un a) = (𝐓).readerCount a)
    (hlo : ∀ x l, loT (tl x l) = (𝐋).lo l ((routeEx X).letterOf x))
    (hmate : ∀ x, (𝐋).σ ((routeEx X).letterOf (dualLetter x)) = ((𝐋).σ ((routeEx X).letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) ((𝐋).σ ((routeEx X).letterOf x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, (𝐓).letterSort (loT (dualLetter y)) = (𝐓).letterSort (loT y))
    (letterCup : ∀ a : Letter,
      OExpr (𝐓₀).signature [] [(routeEx X).letterOf a, (routeEx X).letterOf (dualLetter a)])
    (mk : StartMarks) (D₀ : List (Fin d) → DecoReading (𝐓₀)) (Y : List (Fin d))
    {κ₀ : ℕ → Equiv.Perm (ClassVariant D DL DR C)} (Tm : List (ℕ × DecoSel (𝐓₀) ℕ)) (pvO : ℕ → 𝐆)
    (hTm : inst% ∀ k, ((Tm.lookup k).getD (.lit [])).map pvO =
      (((DFW).2.2.1.lookup k).getD (.lit [])).map (AccTerm.eval (fun j => (⟨(LR j).1, (LR j).2⟩ : 𝐆)) fun _ => 1))
    (hκ₀ : inst% ∀ i u, TypesNode 𝐋 (routeEx X).letterOf STW (fun h => (PVW h).right) PZ i u →
      TypesNode 𝐋 (routeEx X).letterOf STW (fun h => (PVW h).right) PZ i (κ₀ i))
    (hrun : inst% ∀ off, off ∈ (DFW).2.2.1.map Prod.fst → (KD).getD off 0 ≠ 1 → (KD).getD off 0 ≠ 2 →
      (KD).getD off 0 ≠ 3 → PiecesShort (routeEx X).letterOf (compactProg CRB PZ) ((ORG) off))
    (hty : inst% ∀ off, off ∈ (DFW).2.2.1.map Prod.fst →
      TypedSelM (routeSlotTwistR X) PVW (routeEx X).letterOf (compactProg CRB PZ) STW (MO off) ((LIW).getD off []))
    (k : ℕ)
    (hpN : inst% ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = false → PathTerm (MO k))
    (hrunN : inst% ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = false →
      RunsAlong 𝐋 ((LIW).getD k []) (decoSelLetters (routeEx X).letterOf (compactProg CRB PZ) (MO k)) ∨
        RunLiftsIn 𝐋 (routeEx X).letterOf (compactProg CRB PZ) (MO k) ((LIW).getD k []) ∧
          RunLiftsIn 𝐋 (routeEx X).letterOf PZ ((RV) k) ((LIW).getD k []))
    (htyR : inst% ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = true →
      TypedSelM (routeSlotTwistR X) PVW (routeEx X).letterOf PZ STW ((RV) k) ((LIW).getD k []))
    (hliftsR : inst% ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = true →
      usedLifts 𝐋 (routeEx X).letterOf (compactProg CRB PZ) (MO k) ((LIW).getD k []) =
        usedLifts 𝐋 (routeEx X).letterOf PZ ((RV) k) ((LIW).getD k []))
    (hcap : inst% (KD).getD k 0 = 2 → ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = false →
      (expandM (compactProg CRB PZ) (normAt (compactProg CRB PZ).len ((KD).getD k 0)
          (mergedOracle (compactProg CRB PZ) PVW (routeRail X) (compactTurns CRB (PZ).length) ORG k))).map
          (letterValue PVW) =
        (expandM (compactProg CRB PZ) (mergedOracle (compactProg CRB PZ) PVW (routeRail X)
          (compactTurns CRB (PZ).length) ORG k)).map (letterValue PVW)) :
    inst% (decoAlg (typedDecoProgram 𝐋 (routeEx X).letterOf tl PF)
        (rwDT (routeTD X (routeTyping X)) 𝐟 𝐜 (routePerm X) (routeDatumAt X (routeTyping X))
          (routeTwist X (routeTyping X)) 𝔞 (𝐓₀).readerCount 𝐡𝐫 code (routeEx X) loT un hcount (routeSlotTwistR X)
          PF CF mk (CRB).words D₀ Y)).den
        (rwOr (routeTD X (routeTyping X)) 𝐟 𝐜 (routePerm X) (routeDatumAt X (routeTyping X))
          (routeTwist X (routeTyping X)) 𝔞 (𝐓₀).readerCount 𝐡𝐫 code (routeEx X) 𝐡𝐫 (routeSlotTwistR X) PF CF
          (normTurns (PF).len KD (routeMerged CRB PCW PHI (routeRail X) (CRB).turns OT).1)
          (routeMerged CRB PCW PHI (routeRail X) (CRB).turns OT).2 WPW Y k) =
      (decoAlg (typedDecoProgram 𝐋 (routeEx X).letterOf tl PZ)
        (tdReading (D₀ Y) loT un hcount (fun h => (PVW h).left) PZ 𝔞 κ₀)).den
        (tdOracleL 𝐋 (routeEx X).letterOf 𝐡𝐫 PZ (tableOracle Tm fun m => (pvO m).left) LIR k) := by
  have hleaf : (fun j => (⟨(LR j).1, (LR j).2⟩ : 𝐆)) = fun j => (⟨(LW j).1, (LW j).2⟩ : 𝐆) := by
    rw [routeWalk_liftLeaf X hT hprobes typed hlabels hLC hpos hS CRB 𝐋 code]
  have hrv : ∀ k, ((Tm.lookup k).getD (.lit [])).map pvO = (((DFW).2.2.1.lookup k).getD (.lit [])).map
      (AccTerm.eval (fun j => (⟨(LW j).1, (LW j).2⟩ : 𝐆)) fun _ => 1) := fun k => by
    rw [hTm k, hleaf]
  have hslk : ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = false →
      slotDataM (routeSlotTwistR X) PVW PZ ((RV) k) = slotDataM (routeSlotTwistR X) PVW (compactProg CRB PZ) (MO k) :=
    fun hr => by
      beta_reduce
      rw [hrv k]
      exact routeDen_slotsKinds X (routeSlotTwistR X) hT hprobes typed hlabels hLC hpos TP hss hrd PHI
        (fun j => (⟨(LW j).1, (LW j).2⟩ : 𝐆)) k (fun h2 => hcap h2 hr) hr
  rw [show (tableOracle Tm fun m => (pvO m).left) = fun k => ((RV) k).map fun x => x.left from
      funext fun k => tableOracle_eq_map (routeSlotTwistR X) pvO Tm k,
    ← routeWalk_slotLifts X hT hprobes typed hlabels hLC hpos hS CRB 𝐋 letterCup 1]
  have a := den_rwOr_replay (C := routeTD X (routeTyping X)) (f := 𝐟) (conj := 𝐜) (s := routePerm X)
    (C₀ := routeDatumAt X (routeTyping X)) (A := routeTwist X (routeTyping X)) (act := 𝔞) (hreaders := 𝐡𝐫)
    (code := code) (X := routeEx X) (tl := tl) (loT := loT) (un := un) (hcount := hcount) (hτ := routeSlotTwistR X)
    (pv := PVW) (st := STW) (hpos := hpos) hlo hmate hdual hsd (c := CF) (mk := mk) (wp := WPW) (D₀ := D₀) (Y := Y)
    (rail := routeRail X) (S := CRB) (P₀ := PZ) (Pc := PCW) (ψ := phiOf PHI) (cv := (CRB).turns) (origins := ORG)
    (kinds := KD) (rv := RV) (κ₀ := κ₀) (tab := PHI) (origs := OT) (build_words_zero _) rfl rfl rfl rfl
    (fun _ => rfl) hκ₀ (fun off => off ∈ (DFW).2.2.1.map Prod.fst) LIW rfl
    (routeDen_offKeys X hT hprobes typed hlabels hLC hpos TP ss rd)
    (fun off _ => routeDen_moved X hT hprobes typed hlabels hLC hpos hS off)
  exact a hrun
    (fun off _ _ hr => routeDen_whole X hT hprobes typed hlabels hLC hcaps hcups hpos CRB off hr)
    hty k hpN
    (fun hr => by
      rw [hrv k]
      exact routeDen_pathTerm X (routeSlotTwistR X) hpos PVW (fun j => (⟨(LW j).1, (LW j).2⟩ : 𝐆)) _ _ k (hpN hr)
        (by rw [← hrv k]; exact hslk hr))
    hslk hrunN htyR
    (fun hr => by
      rw [hrv k]
      exact routeDen_slotsOff X (routeSlotTwistR X) hT hprobes typed hlabels hLC hcaps hcups hpos TP hss hrd PHI
        (routeStripL X) TLab (fun j => (⟨(LW j).1, (LW j).2⟩ : 𝐆)) k hr)
    hliftsR
    (fun hr => routeDen_noRail X (routeSlotTwistR X) hT hprobes typed hlabels hLC hcaps hcups hpos CRB PVW _ _ _ k
      hr)

end Route

end SymPlGH.Record.Direct
