module

public import SymPlGH.Even.Direct.DenRouteWire
public import SymPlGH.Even.Direct.DenKindNodes
public import SymPlGH.Even.Direct.DenWordKinds
public import SymPlGH.Even.Direct.DenCapRwOr
public import SymPlGH.Even.Direct.Route.RouteCompatLift
public import SymPlGH.Even.Direct.Route.RouteTypedLinks
public import SymPlGH.Even.Direct.Route.RouteLiftPremises
public import SymPlGH.Util.InstantiatedTerm

/-!
# The turn tuple of the walk of an entry of the route against its replay

Lemmas 14.23 and 14.37, the diagonal rule of Section 14 (moving a selection through
the bend gives the dual selection at the same slot), Lemmas 14.22 and 14.36, at the typed datum of
Lemmas 13.25 and 14.37. At a read cap of the expression of an entry whose key carries no rail, the
typed oracle of the walk
and the replay value read through the table `Tm` of the replay select words of two halves with one second half, the
walk word diagonal (`routeWalk_capHalves`): the merged value is along one path (`routeDen_pathKinds`) with the slots of
the replay value (`routeDen_slots` at the kind `0`), its letter midpoint aligned when that of its compact value is, and
`capHalves_rwOr` applies. So wherever the turn tuple of the replay is compatible it is the turn tuple of the walk
(`routeWalk_turns`): the walk does not see the moved ports (`oracleTurns_mapAddr`), the walk and the replay select
one word off the read caps without rails (`routeWalk_den`), and `oracleTurns_eq_of_capHalves` applies. A word node
of the compiled expression, moved, is the word node of the expression of the entry at its place
(`wordNodeAt_mapAddr_of`), with its leaf flag (`leafFlagOf_mapAddr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph
open PlanarCounting.Statement (ExactFieldPresentation)

section Kinds

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **A word node of kind `2` of the moved text is a cap.** -/
theorem cap_of_wordKinds_mapAddr (stripL : ℕ → Bool) (trLabel : ℕ) (g : ℕ × Bool → ℕ × Bool)
    {c : CExpr R₀.signature} {k : ℕ} {J : CExpr R₀.signature} (hJ : CutGraph.WordNodeAt c k J)
    (h2 : (wordKinds stripL trLabel (c.mapAddr g)).getD k 0 = 2) : ∃ q, J = .cap q := by
  rw [wordKinds_mapAddr] at h2
  obtain ⟨q, hq⟩ := cap_of_wordKinds stripL trLabel c k h2
  exact ⟨q, wordNodeAt_unique c k hJ hq⟩

/-- **A cap word node of an expression has kind `2` in the moved text.** -/
theorem kind_of_wordNodeAt_cap_mapAddr (stripL : ℕ → Bool) (trLabel : ℕ) (g : ℕ × Bool → ℕ × Bool)
    {c : CExpr R₀.signature} {k : ℕ} {q : ℕ × Bool} (h : CutGraph.WordNodeAt c k (.cap q)) :
    (wordKinds stripL trLabel (c.mapAddr g)).getD k 0 = 2 := by
  rw [wordKinds_mapAddr]
  exact kind_of_wordNodeAt_cap stripL trLabel c k h

/-- **A word node of an expression, moved, is the word node of the moved text at its place.** -/
theorem wordNodeAt_mapAddr_of (g : ℕ × Bool → ℕ × Bool) :
    ∀ (c : CExpr R₀.signature) (k : ℕ) (J : CExpr R₀.signature), CutGraph.WordNodeAt c k J →
      CutGraph.WordNodeAt (c.mapAddr g) k (J.mapAddr g)
  | .table l s t, k, J, h => by
      obtain ⟨h1, rfl⟩ := h
      exact (⟨h1, rfl⟩ : k = 0 ∧ (CExpr.table l s t : CExpr R₀.signature).mapAddr g = .table l (g s) (g t))
  | .identity q, k, J, h => by
      obtain ⟨h1, rfl⟩ := h
      exact (⟨h1, rfl⟩ : k = 0 ∧ (CExpr.identity q : CExpr R₀.signature).mapAddr g = .identity (g q))
  | .cup q, k, J, h => by
      obtain ⟨h1, rfl⟩ := h
      exact (⟨h1, rfl⟩ : k = 0 ∧ (CExpr.cup q : CExpr R₀.signature).mapAddr g = .cup (g q))
  | .cap q, k, J, h => by
      obtain ⟨h1, rfl⟩ := h
      exact (⟨h1, rfl⟩ : k = 0 ∧ (CExpr.cap q : CExpr R₀.signature).mapAddr g = .cap (g q))
  | .comp f h, k, J, hJ => by
      show CutGraph.WordNodeAt (f.mapAddr g) k (J.mapAddr g) ∨ (wordCount (f.mapAddr g) ≤ k ∧
        CutGraph.WordNodeAt (h.mapAddr g) (k - wordCount (f.mapAddr g)) (J.mapAddr g))
      rcases hJ with hJ | ⟨hle, hJ⟩
      · exact Or.inl (wordNodeAt_mapAddr_of g f k J hJ)
      · rw [wordCount_mapAddr]
        exact Or.inr ⟨hle, wordNodeAt_mapAddr_of g h _ J hJ⟩
  | .tensor f h, k, J, hJ => by
      show CutGraph.WordNodeAt (f.mapAddr g) k (J.mapAddr g) ∨ (wordCount (f.mapAddr g) ≤ k ∧
        CutGraph.WordNodeAt (h.mapAddr g) (k - wordCount (f.mapAddr g)) (J.mapAddr g))
      rcases hJ with hJ | ⟨hle, hJ⟩
      · exact Or.inl (wordNodeAt_mapAddr_of g f k J hJ)
      · rw [wordCount_mapAddr]
        exact Or.inr ⟨hle, wordNodeAt_mapAddr_of g h _ J hJ⟩
  | .occ _, _, _, hJ => hJ.elim
  | .read _, _, _, hJ => hJ.elim
  | .select _, _, _, hJ => hJ.elim

/-- **Moving the addresses keeps the leaf flag of a word node.** -/
theorem leafFlagOf_mapAddr (isLeaf : ℕ → Bool) (g : ℕ × Bool → ℕ × Bool) (J : CExpr R₀.signature) :
    leafFlagOf isLeaf (J.mapAddr g) = leafFlagOf isLeaf J := by
  cases J <;> rfl

end Kinds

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

/-- **At a read cap without rails the typed oracle of the walk of an entry of the route and the replay value select
words of two halves with one second half, the walk word diagonal** (Lemmas 14.23 and 14.37, the diagonal rule of
Section 14, Lemmas 14.22 and 14.36; Lemmas 13.25 and 14.37): `capHalves_rwOr` over the compressed
program `PF` of the cut graph of the
respelled terminal state, against the decorated replay `𝒫` read through the table `Tm` of the replay. The merged value
is along one path (`routeDen_pathKinds`) with the slots of the replay value (`routeDen_slots` at the kind `0`); it is
the compact value placed after the replay program (`mergedOracle_railFree_compact`), whose letter midpoint is aligned
(`hmid`); the lifts run along the letters of the merged value and of its split; the replay value is typed at them. -/
theorem routeWalk_capHalves {p : MacroState} (hT : TerminalState TT p)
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
    (huntyped : ∀ l a, un ((𝐋).lo l a) = a)
    (letterCup : ∀ a : Letter,
      OExpr (𝐓₀).signature [] [(routeEx X).letterOf a, (routeEx X).letterOf (dualLetter a)])
    (mk : StartMarks) (D₀ : List (Fin d) → DecoReading (𝐓₀)) (Y : List (Fin d))
    (hstart : ∀ lab x, ((D₀ Y).start lab ((routeEx X).letterOf (dualLetter x))).val =
      ((D₀ Y).start lab ((routeEx X).letterOf x)).val)
    {κ₀ : ℕ → Equiv.Perm (ClassVariant D DL DR C)} (Tm : List (ℕ × DecoSel (𝐓₀) ℕ)) (pvO : ℕ → 𝐆)
    (hTm : inst% ∀ k, ((Tm.lookup k).getD (.lit [])).map pvO =
      (((DFW).2.2.1.lookup k).getD (.lit [])).map (AccTerm.eval (fun j => (⟨(LR j).1, (LR j).2⟩ : 𝐆)) fun _ => 1))
    (hκ₀ : inst% ∀ i u, TypesNode 𝐋 (routeEx X).letterOf STW (fun h => (PVW h).right) PZ i u →
      TypesNode 𝐋 (routeEx X).letterOf STW (fun h => (PVW h).right) PZ i (κ₀ i))
    (hrun : inst% ∀ off, off ∈ (DFW).2.2.1.map Prod.fst → (KD).getD off 0 ≠ 1 → (KD).getD off 0 ≠ 2 →
      (KD).getD off 0 ≠ 3 → PiecesShort (routeEx X).letterOf (compactProg CRB PZ) ((ORG) off))
    (hty : inst% ∀ off, off ∈ (DFW).2.2.1.map Prod.fst →
      TypedSelM (routeSlotTwistR X) PVW (routeEx X).letterOf (compactProg CRB PZ) STW (MO off) ((LIW).getD off []))
    (k : ℕ) (hk2 : inst% (KD).getD k 0 = 2)
    (hrf : inst% ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = false)
    (hmid : inst% 2 * (((TAU k).refs.take (midRefs (CRB).extra.len (TAU k))).map fun r => (CRB).extra.len r.1).sum =
      ((TAU k).refs.map fun r => (CRB).extra.len r.1).sum)
    (hrunN : inst% RunsAlong 𝐋 ((LIW).getD k []) (decoSelLetters (routeEx X).letterOf (compactProg CRB PZ) (MO k)))
    (hrunM : inst% RunsAlong 𝐋 ((LIW).getD k []) (decoSelLetters (routeEx X).letterOf (compactProg CRB PZ) (MM k)))
    (htyC : inst% TypedSelM (routeSlotTwistR X) PVW (routeEx X).letterOf PZ STW ((RV) k) ((LIW).getD k [])) :
    inst% ∃ m, ((AW).den (OW k)).length = m + m ∧ ((AZ).den (OZ k)).length = m + m ∧
      ((AW).den (OW k)).drop m = ((AZ).den (OZ k)).drop m ∧ TurnDiag m ((𝐓).posOf ((AW).den (OW k))) := by
  have hleaf : (fun j => (⟨(LR j).1, (LR j).2⟩ : 𝐆)) = fun j => (⟨(LW j).1, (LW j).2⟩ : 𝐆) := by
    rw [routeWalk_liftLeaf X hT hprobes typed hlabels hLC hpos hS CRB 𝐋 code]
  have hrv : ∀ k, ((Tm.lookup k).getD (.lit [])).map pvO = (((DFW).2.2.1.lookup k).getD (.lit [])).map
      (AccTerm.eval (fun j => (⟨(LW j).1, (LW j).2⟩ : 𝐆)) fun _ => 1) := fun k => by
    rw [hTm k, hleaf]
  have hM : (MM k) = ((TAU k).shiftRefs (PZ).length).map PVW := by
    have h := mergedOracle_railFree_compact CRB PZ PVW (routeRail X) ORG k hrf
    exact h
  have hpM : PathTerm (MM k) :=
    routeDen_pathKinds X hT hprobes typed hlabels hLC hpos TP ss rd PHI PVW k hrf (Or.inr (Or.inl hk2))
  have hmidM : 2 * (((MM k).refs.take (midRefs (compactProg CRB PZ).len (MM k))).map
      fun r => (compactProg CRB PZ).len r.1).sum = ((MM k).refs.map fun r => (compactProg CRB PZ).len r.1).sum := by
    rw [hM]
    exact aligned_shiftRefs_map (PZ).length (len_compactProg CRB PZ) PVW (TAU k) hmid
  have hsl0 := routeDen_slots X (routeSlotTwistR X) hT hprobes typed hlabels hLC hpos TP hss hrd []
    (fun j => (⟨(LW j).1, (LW j).2⟩ : 𝐆)) k (fun h => by simp at h) (fun h => by simp at h) hrf
  rw [List.getD_nil, normAt_zero] at hsl0
  have hslM : CutGraph.slotDataM (routeSlotTwistR X) PVW PZ ((RV) k) =
      CutGraph.slotDataM (routeSlotTwistR X) PVW (compactProg CRB PZ) (MM k) := by
    beta_reduce
    rw [hrv k]
    exact hsl0
  have hpR : PathTerm ((RV) k) := by
    beta_reduce
    rw [hrv k]
    exact routeDen_pathTerm X (routeSlotTwistR X) hpos PVW (fun j => (⟨(LW j).1, (LW j).2⟩ : 𝐆)) _ _ k hpM
      (by rw [← hrv k]; exact hslM)
  rw [show (tableOracle Tm fun m => (pvO m).left) = fun k => ((RV) k).map fun x => x.left from
      funext fun k => tableOracle_eq_map (routeSlotTwistR X) pvO Tm k,
    ← routeWalk_slotLifts X hT hprobes typed hlabels hLC hpos hS CRB 𝐋 letterCup 1]
  have a := capHalves_rwOr (C := routeTD X (routeTyping X)) (f := 𝐟) (conj := 𝐜) (s := routePerm X)
    (C₀ := routeDatumAt X (routeTyping X)) (A := routeTwist X (routeTyping X)) (act := 𝔞) (hreaders := 𝐡𝐫)
    (code := code) (X := routeEx X) (tl := tl) (loT := loT) (un := un) (hcount := hcount) (hτ := routeSlotTwistR X)
    (pv := PVW) (st := STW) (hpos := hpos) hlo hmate hdual hsd (c := CF) (mk := mk) (wp := WPW) (D₀ := D₀) (Y := Y)
    huntyped hstart (rail := routeRail X) (S := CRB) (P₀ := PZ) (Pc := PCW) (ψ := phiOf PHI) (cv := (CRB).turns)
    (origins := ORG) (kinds := KD) (rv := RV) (κ₀ := κ₀) (tab := PHI) (origs := OT) (build_words_zero _) rfl rfl rfl
    rfl (fun _ => rfl) hκ₀ (fun off => off ∈ (DFW).2.2.1.map Prod.fst) LIW rfl
    (routeDen_offKeys X hT hprobes typed hlabels hLC hpos TP ss rd)
    (fun off _ => routeDen_moved X hT hprobes typed hlabels hLC hpos hS off)
  exact a hrun
    (fun off _ _ hr => routeDen_whole X hT hprobes typed hlabels hLC hcaps hcups hpos CRB off hr)
    hty k hk2 hpM hmidM hpR hslM hrunN hrunM htyC

/-- **Wherever the turn tuple of the replay is compatible it is the turn tuple of the walk of the entry**
(Lemmas 14.23 and 14.37, the diagonal rule of Section 14, Lemmas 14.22 and 14.36; Lemmas 13.25 and 14.37; decision of
the den bridge at
the read caps): the walk fits the expression of the entry and does not see its moved ports (`oracleTurns_mapAddr`,
`wordLengths_of_oracleFits_mapAddr`); off the read caps without rails the walk and the replay select one word
(`routeWalk_den`), at the read caps without rails two words of two halves with one second half, the walk word diagonal
(`routeWalk_capHalves`), and the read caps of the replay have two turn slots per letter of their words
(`length_turnCoords_wordCapAt`); so `oracleTurns_eq_of_capHalves` applies at every compatible replay tuple. At a
key without rails the lifts run along the letters of the split value at every word node other than an island leaf
(`hrunN`), and inside the references of the split value and of the replay value at an island leaf (`hleafR`). -/
theorem routeWalk_turns {p : MacroState} (hT : TerminalState TT p)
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
    (huntyped : ∀ l a, un ((𝐋).lo l a) = a)
    (letterCup : ∀ a : Letter,
      OExpr (𝐓₀).signature [] [(routeEx X).letterOf a, (routeEx X).letterOf (dualLetter a)])
    (mk : StartMarks) (D₀ : List (Fin d) → DecoReading (𝐓₀)) (Y : List (Fin d))
    (hstart : ∀ lab x, ((D₀ Y).start lab ((routeEx X).letterOf (dualLetter x))).val =
      ((D₀ Y).start lab ((routeEx X).letterOf x)).val)
    {κ₀ : ℕ → Equiv.Perm (ClassVariant D DL DR C)} (Tm : List (ℕ × DecoSel (𝐓₀) ℕ)) (pvO : ℕ → 𝐆)
    (hTm : inst% ∀ k, ((Tm.lookup k).getD (.lit [])).map pvO =
      (((DFW).2.2.1.lookup k).getD (.lit [])).map (AccTerm.eval (fun j => (⟨(LR j).1, (LR j).2⟩ : 𝐆)) fun _ => 1))
    (hκ₀ : inst% ∀ i u, TypesNode 𝐋 (routeEx X).letterOf STW (fun h => (PVW h).right) PZ i u →
      TypesNode 𝐋 (routeEx X).letterOf STW (fun h => (PVW h).right) PZ i (κ₀ i))
    (hrun : inst% ∀ off, off ∈ (DFW).2.2.1.map Prod.fst → (KD).getD off 0 ≠ 1 → (KD).getD off 0 ≠ 2 →
      (KD).getD off 0 ≠ 3 → PiecesShort (routeEx X).letterOf (compactProg CRB PZ) ((ORG) off))
    (hty : inst% ∀ off, off ∈ (DFW).2.2.1.map Prod.fst →
      TypedSelM (routeSlotTwistR X) PVW (routeEx X).letterOf (compactProg CRB PZ) STW (MO off) ((LIW).getD off []))
    (hpN : inst% ∀ k, ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = false → PathTerm (MO k))
    (hrunN : inst% ∀ k J, CutGraph.WordNodeAt CF k J → leafFlagOf (leafOfCore CO) J = false →
      ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = false →
      RunsAlong 𝐋 ((LIW).getD k []) (decoSelLetters (routeEx X).letterOf (compactProg CRB PZ) (MO k)))
    (hleafR : inst% ∀ k J, CutGraph.WordNodeAt CF k J → leafFlagOf (leafOfCore CO) J = true →
      ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = false →
      RunLiftsIn 𝐋 (routeEx X).letterOf (compactProg CRB PZ) (MO k) ((LIW).getD k []) ∧
        RunLiftsIn 𝐋 (routeEx X).letterOf PZ ((RV) k) ((LIW).getD k []))
    (htyR : inst% ∀ k, ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = true →
      TypedSelM (routeSlotTwistR X) PVW (routeEx X).letterOf PZ STW ((RV) k) ((LIW).getD k []))
    (hliftsR : inst% ∀ k, ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = true →
      usedLifts 𝐋 (routeEx X).letterOf (compactProg CRB PZ) (MO k) ((LIW).getD k []) =
        usedLifts 𝐋 (routeEx X).letterOf PZ ((RV) k) ((LIW).getD k []))
    (hmid : inst% ∀ k, (KD).getD k 0 = 2 → ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = false →
      2 * (((TAU k).refs.take (midRefs (CRB).extra.len (TAU k))).map fun r => (CRB).extra.len r.1).sum =
        ((TAU k).refs.map fun r => (CRB).extra.len r.1).sum)
    (hrunM : inst% ∀ k, (KD).getD k 0 = 2 → ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = false →
      RunsAlong 𝐋 ((LIW).getD k []) (decoSelLetters (routeEx X).letterOf (compactProg CRB PZ) (MM k)))
    (htyC : inst% ∀ k, (KD).getD k 0 = 2 → ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = false →
      TypedSelM (routeSlotTwistR X) PVW (routeEx X).letterOf PZ STW ((RV) k) ((LIW).getD k []))
    {Q : inst% CExpr (𝐓₀).signature → (AW).Sel → Prop} (hfit : inst% OracleFits WPW (AW) (OW) Q CF 0)
    (hrT : ∀ a, (𝐓).readerCount a ≤ d) (inProgram outP : CExpr (𝐓₀).signature → Equiv.Perm (ClassVariant D DL DR C))
    (couponOutL : Equiv.Perm (ClassVariant D DL DR C) → Fin (𝐓₀).signature.coupons → (𝐓).Perms →
      TSel (𝐓₀).readerCount → TSel (𝐓₀).readerCount)
    (carries : Fin (𝐓₀).signature.coupons → Bool)
    (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → Equiv.Perm (ClassVariant D DL DR C) → List (Fin d) →
      TSel (𝐓₀).readerCount → Prop)
    (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → Equiv.Perm (ClassVariant D DL DR C) → List (Fin d) →
      TSel (𝐓₀).readerCount → TSel (𝐓₀).readerCount)
    (ρ : Equiv.Perm (ClassVariant D DL DR C)) (y : List (Fin d)) (σ : TSel (𝐓₀).readerCount)
    (hc : inst% (𝐋).StrandCompatibleCL 𝐡𝐫 code 𝔞 inProgram outP (routeEx X) WR letterCup couponOutL carries tabC tabF ρ CR y
      (oracleTurns hrT (AZ) (OZ) CR 0) σ) :
    inst% oracleTurns hrT (AW) (OW) CF 0 = oracleTurns hrT (AZ) (OZ) CR 0 := by
  have hDF := routeDecoFinalW_fst X (p := p) hpos
  have hPM : (CR).PortsMoved WR (eraseDecorated PF) (fun q => (phiOf PHI q.1, q.2)) := by
    rw [← hDF]
    exact routeWalk_portsMoved X hT hprobes typed hlabels hLC hpos hS CRB
  have hfit' : OracleFits WPW (AW) (OW) Q ((CR).mapAddr fun q => (phiOf PHI q.1, q.2)) 0 := by
    rw [← hDF]
    exact hfit
  have hlenA := wordLengths_of_oracleFits_mapAddr (routeEx X) WR letterCup CR 0 hPM hfit'
  have hJ' : ∀ k J, CutGraph.WordNodeAt CR k J → CutGraph.WordNodeAt (DFW).1 k J := fun k J hJ => by
    rw [hDF]
    exact hJ
  have hJF : ∀ k J, CutGraph.WordNodeAt (DFW).1 k J →
      CutGraph.WordNodeAt CF k (J.mapAddr fun q => (phiOf PHI q.1, q.2)) := fun k J hJ =>
    wordNodeAt_mapAddr_of _ _ k J hJ
  have hrunNk : ∀ k J, CutGraph.WordNodeAt (DFW).1 k J →
      ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = false →
      RunsAlong 𝐋 ((LIW).getD k []) (decoSelLetters (routeEx X).letterOf (compactProg CRB PZ) (MO k)) ∨
        RunLiftsIn 𝐋 (routeEx X).letterOf (compactProg CRB PZ) (MO k) ((LIW).getD k []) ∧
          RunLiftsIn 𝐋 (routeEx X).letterOf PZ ((RV) k) ((LIW).getD k []) := fun k J hJ hrf => by
    cases hl : leafFlagOf (leafOfCore CO) J with
    | false => exact Or.inl (hrunN k _ (hJF k J hJ) (by rw [leafFlagOf_mapAddr]; exact hl) hrf)
    | true => exact Or.inr (hleafR k _ (hJF k J hJ) (by rw [leafFlagOf_mapAddr]; exact hl) hrf)
  have hden : ∀ k J, CutGraph.WordNodeAt (DFW).1 k J → (∀ h2 : (KD).getD k 0 = 2,
      ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = true) →
      (AW).den (OW k) = (AZ).den (OZ k) := fun k J hJ hk =>
    routeWalk_den X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd code tl loT un hcount hlo hmate
      hdual hsd letterCup mk D₀ Y Tm pvO hTm hκ₀ hrun hty k (hpN k) (hrunNk k J hJ) (htyR k) (hliftsR k)
      fun h2 hr => by
        rw [hk h2] at hr
        exact absurd hr (by decide)
  have h1 := congrArg (fun c => oracleTurns hrT (AW) (OW) (c.mapAddr fun q => (phiOf PHI q.1, q.2)) 0) hDF
  have h2 := oracleTurns_mapAddr hrT (AW) (OW) (fun q => (phiOf PHI q.1, q.2)) CR 0
  have e1 : oracleTurns hrT (AW) (OW) CF 0 = oracleTurns hrT (AW) (OW) CR 0 := h1.trans h2
  refine e1.trans ?_
  refine oracleTurns_eq_of_capHalves (routeEx X) WR letterCup hrT 𝐋 𝐡𝐫 code 𝔞 inProgram outP couponOutL carries tabC tabF
    ρ CR y σ 0 hlenA (fun _ q _ hne => length_turnCoords_wordCapAt (routeEx X) WR letterCup (routeLetterCap X)
      (routeRail X) (fun a => readSlots_letterCapOf _ _ a) (fun _ => rfl) q hne) (fun k J hJ hnc => ?_)
    (fun k q hJ => ?_) hc
  · rw [Nat.zero_add]
    refine hden k J (hJ' k J hJ) fun h2 => ?_
    obtain ⟨q, hq⟩ := cap_of_wordKinds_mapAddr (routeStripL X) TLab (fun q => (phiOf PHI q.1, q.2)) (hJ' k J hJ) h2
    exact absurd hq (hnc q)
  · rw [Nat.zero_add]
    have hk2 : (KD).getD k 0 = 2 :=
      kind_of_wordNodeAt_cap_mapAddr (routeStripL X) TLab (fun q => (phiOf PHI q.1, q.2)) (hJ' k _ hJ)
    by_cases hr : ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = true
    · exact Or.inl (hden k _ (hJ' k _ hJ) fun _ => hr)
    · have hrf : ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = false := by simpa using hr
      have hch := routeWalk_capHalves X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd code tl loT un
        hcount hlo hmate hdual hsd huntyped letterCup mk D₀ Y hstart Tm pvO hTm hκ₀ hrun hty k hk2 hrf
        (hmid k hk2 hrf) (hrunN k _ (hJF k _ (hJ' k _ hJ)) rfl hrf) (hrunM k hk2 hrf) (htyC k hk2 hrf)
      exact Or.inr hch

end Route

end SymPlGH.Record.Direct
