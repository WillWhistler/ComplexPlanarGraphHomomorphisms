module

public import SymPlGH.Even.Direct.DenRouteRails
public import SymPlGH.Even.Direct.DenWordKinds
public import SymPlGH.Even.Direct.DenRailFreeCut
public import SymPlGH.Even.Direct.Cut.CutRailKeys
public import SymPlGH.Even.Direct.Route.RouteCutRailsOff
public import SymPlGH.Even.Direct.Cut.CutCapNodes
public import SymPlGH.Even.Direct.Route.RoutePiecesPure
public import SymPlGH.Even.Direct.CompactPhiW
public import SymPlGH.Even.Direct.Cut.CutRunLabels
public import SymPlGH.Even.Direct.Route.RouteEnvIn

/-!
# The premises of the den bridge at the keys of the route

Lemma 14.37 (the rails are put back into the values of the keys; the rails are
never selected at a block), at the merged values of an entry of the route over the compact program of the positions
with sharing of the cut graph, against the values of the instrumented elimination of the decorated replay read at the
leaves with the frames at `1`.

Off the keys of the elimination there is neither a compact value nor a piece (`routeDen_offKeys`); every stretch of a
key lies on a node of the decorated replay moved by the address map to a node with its word (`routeDen_moved`). A key
whose pieces carry a rail reads explicit words only (`routeRailKeys_explicit`), so it is no read cup and no read cap of
the expression of the entry (`routeDen_railKinds`: the pieces of those are the two readings of the port word,
`cupRail_origins`, `capRail_origins`), no stretch is read there (`routeDen_whole`), no slot of the split merged value
is on the rails (`routeDen_noRail`), and the split keeps the merged value, whose slots are those of the value of the
elimination off the rails (`routeDen_slotsOff`, from `mergedSlotDataOff_railKey`). At a key without rails the split
merged value has the slots of the value of the elimination (`routeDen_slots`, from `mergedSlotData_railFree` and
`slotDataM_replay_normAt_railFree`), and the value of the elimination is along one path when the split merged value
is (`routeDen_pathTerm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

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

local notation "TT" => routeTable X (routeTyping X)
local notation "TLab" => (routeTable X (routeTyping X)).transportLabel
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
local notation "LO" => (routeTableSide X).NT.listOne
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
local notation "FK[" p ", " hpos "]" =>
  finalKt (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) (respellState p)
local notation "DFW[" p ", " hpos "]" =>
  decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) (respellState p)
local notation "OP[" p ", " hpos "]" =>
  originPieces (routeEx X) (routeTableSide X).NT (routeDeco X p) hpos TLab CO (routeRail X) (respellState p)
local notation "OT[" p ", " hpos "]" => (FK[p, hpos]).2.2.1.map fun t => (t.1, OP[p, hpos] t.2)
local notation "CRB[" p ", " hpos ", " TP ", " ss ", " rd "]" =>
  (cutReadsOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) LO TS (respellState p)
    TP ss rd).build
local notation "CRM[" p ", " hpos ", " TP ", " ss ", " rd "]" =>
  cutReadsOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) LO TS (respellState p)
    TP ss rd
local notation "PZ[" p "]" => (routeDeco X p).prog (respellState p)
local notation "PCW[" p ", " S "]" =>
  compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts
local notation "PHI[" p ", " S "]" =>
  phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts

/-- **Off the keys of the instrumented elimination there is neither a compact value nor a piece** (Lemma 14.34): the
keys of the positions with sharing and of the origins are those of the elimination. -/
theorem routeDen_offKeys {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : TablePieces LO TS) (ss : List CEnd) (rd : ℕ → ℕ → List (ℕ × ℕ)) :
    ∀ off, ¬ off ∈ (DFW[p, hpos]).2.2.1.map Prod.fst →
      (CRB[p, hpos, TP, ss, rd]).turns.lookup off = none ∧ ((OT[p, hpos]).lookup off).getD [] = [] := by
  have hkeys := keys_fst_route X hT hprobes typed hlabels hLC hpos
  have hkT : (CRB[p, hpos, TP, ss, rd]).turns.map Prod.fst = (DFW[p, hpos]).2.2.1.map Prod.fst := by
    show ((cutReadsOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) LO TS
      (respellState p) TP ss rd).keys.map fun k => (k.1, joinSels (k.2.map
        (cutReadsOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) LO TS
          (respellState p) TP ss rd).segSel))).map Prod.fst = _
    rw [hkeys]
    simp only [cutReadsOf, List.map_map]
    rfl
  have hko : (OT[p, hpos]).map Prod.fst = (DFW[p, hpos]).2.2.1.map Prod.fst := by
    rw [hkeys, List.map_map]
    rfl
  exact offKeys_of_fst _ (CRB[p, hpos, TP, ss, rd]).turns (OT[p, hpos]) (fun o => ((OT[p, hpos]).lookup o).getD [])
    (fun _ => rfl) hkT hko

/-- **Every stretch of a key of the route lies on a node of the decorated replay, moved by the address map to a node of
the compressed program with its word** (Lemma 14.34): a live node or a recipe word (`originPieces_live`), carried by the
address map (`routePhiOfW_origins`). -/
theorem routeDen_moved {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) :
    ∀ off w b s e y, (.inr (w, b, s, e, y) : KeyPiece (routeRd X)) ∈ ((OT[p, hpos]).lookup off).getD [] →
      w < (PZ[p]).length ∧ phiOf PHI[p, S] w < (PCW[p, S]).length ∧
        (PCW[p, S]).word (phiOf PHI[p, S] w) = (PZ[p]).word w := by
  have hlive : ∀ off w b s e y, (.inr (w, b, s, e, y) : KeyPiece (routeRd X)) ∈ ((OT[p, hpos]).lookup off).getD [] →
      (∃ v ∈ (respellState p).1.2.2, ∃ q ∈ v.2, w = (routeDeco X p).addrOf (respellState p) q.1) ∨
        ∃ vi r, (vertexAt (respellState p) vi).1 = .inr r ∧ ∃ t ∈ r.addresses,
          w = (routeDeco X p).raOf (respellState p) t := by
    intro off w b s e y hm
    rw [lookup_map_snd] at hm
    cases ho : (FK[p, hpos]).2.2.1.lookup off with
    | none => rw [ho] at hm; simp at hm
    | some o =>
        rw [ho] at hm
        simp only [Option.map_some, Option.getD_some] at hm
        exact originPieces_live (routeEx X) (routeTableSide X).NT (routeDeco X p) hpos TLab CO (routeRail X)
          (respellState p) o hm
  intro off w b s e y hm
  have hl := routePhiOfW_origins X hT hprobes typed hlabels hLC hS (OT[p, hpos])
    (fun off' w' b' s' e' y' h => by
      rcases hlive off' w' b' s' e' y' h with ⟨_, _, q', _, rfl⟩ | ⟨_, _, _, t', _, rfl⟩
      · exact Or.inl ⟨q'.1, rfl⟩
      · exact Or.inr ⟨t', rfl⟩) off w b s e y hm
  refine ⟨?_, hl.1, hl.2⟩
  rcases hlive off w b s e y hm with ⟨_, _, q', _, rfl⟩ | ⟨_, _, _, t', _, rfl⟩
  · exact addrOf_lt_prog (NT := (routeTableSide X).NT) (listOne := LO) (tsrc := TS) (rail := routeRail X)
      (p := respellState p) q'.1
  · exact raOf_lt_prog (NT := (routeTableSide X).NT) (listOne := LO) (tsrc := TS) (rail := routeRail X)
      (p := respellState p) t'

/-- **No key of the route whose pieces carry a rail is a read cup or a read cap of the expression of an entry**
(Lemma 14.37): the pieces of a read cup or a read cap with a rail are the two readings of its port word
(`cupRail_origins`, `capRail_origins`), while a key with a rail reads explicit words only (`routeRailKeys_explicit`). -/
theorem routeDen_railKinds {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : TablePieces LO TS) (ss : List CEnd) (rd : ℕ → ℕ → List (ℕ × ℕ)) (tab : List (ℕ × ℕ))
    (stripL : ℕ → Bool) (trLabel : ℕ) (k : ℕ)
    (hr : (((OT[p, hpos]).lookup k).getD []).any
      (pieceHasRail (compactProg CRB[p, hpos, TP, ss, rd] PZ[p]) (routeRail X)) = true) :
    (wordKinds stripL trLabel (routeExpr (DFW[p, hpos]).1 tab)).getD k 0 ≠ 1 ∧
      (wordKinds stripL trLabel (routeExpr (DFW[p, hpos]).1 tab)).getD k 0 ≠ 2 := by
  have hexp := routeRailKeys_explicit X hT hprobes typed hlabels hLC hcaps hcups
    (routePortsOff X hT hprobes typed hlabels) hpos CRB[p, hpos, TP, ss, rd] k hr
  have hT' := respellState_terminal TT p hT hprobes
  have hB := baseFacts_route X hT hprobes typed hlabels hLC
  have hSF := startsFacts_route X hT hprobes typed hlabels hLC
  have hpr := portsOff_route X hT'
  have hcoupon : ∀ v ∈ (respellState p).1.2.2, ∀ l, v.1 = .inl l → (routeTableSide X).NT.listOne l = false :=
    fun v hv l hl => (routeDeco_couponNodes X hT hprobes typed v hv l hl).1
  have hrc := hr
  rw [lookup_map_snd] at hrc hexp
  have key : ¬ ((wordKinds stripL trLabel (routeExpr (DFW[p, hpos]).1 tab)).getD k 0 = 1 ∨
      (wordKinds stripL trLabel (routeExpr (DFW[p, hpos]).1 tab)).getD k 0 = 2) := by
    intro hk
    unfold routeExpr at hk
    rw [wordKinds_mapAddr] at hk
    obtain ⟨q, hq⟩ := cupCap_of_wordKinds stripL trLabel _ k hk
    rw [finalExpr_route X hT hprobes typed hlabels hLC hpos] at hq
    rcases hq with hq | hq
    · obtain ⟨p₀, p₁, ho, -⟩ := cupRail_origins (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X) hpos TLab CO
        (routeChartL TT) LO TS (routeRail X) (respellState p) hB hSF.rails hpr TP ss rd hcoupon hq hrc
      have ho' : (((FK[p, hpos]).2.2.1.lookup k).map OP[p, hpos]).getD [] = _ := ho
      rw [ho'] at hexp
      obtain ⟨s, hs⟩ := hexp _ List.mem_cons_self
      cases hs
    · obtain ⟨p₀, p₁, ho⟩ := capRail_origins (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X) hpos TLab CO
        (routeChartL TT) LO TS (routeRail X) (respellState p) hB hSF.rails hpr CRB[p, hpos, TP, ss, rd] hcoupon hq
        hrc
      have ho' : (((FK[p, hpos]).2.2.1.lookup k).map OP[p, hpos]).getD [] = _ := ho
      rw [ho'] at hexp
      obtain ⟨s, hs⟩ := hexp _ List.mem_cons_self
      cases hs
  exact ⟨fun h => key (Or.inl h), fun h => key (Or.inr h)⟩

/-- **No stretch is read at a key of the route whose pieces carry a rail** (the premise `hwhole` of the den bridge). -/
theorem routeDen_whole {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (Sh : SharedPositions (routeRd X)) (off : ℕ)
    (hr : (((OT[p, hpos]).lookup off).getD []).any (pieceHasRail (compactProg Sh PZ[p]) (routeRail X)) = true) :
    ∀ w b s e y, (.inr (w, b, s, e, y) : KeyPiece (routeRd X)) ∈ ((OT[p, hpos]).lookup off).getD [] →
      s = 0 ∧ e = (compactProg Sh PZ[p]).len w ∧
        offIn (compactProg Sh PZ[p]) (routeRail X) w b 0 ((compactProg Sh PZ[p]).len w) = false :=
  wholeStretches_of_explicit (compactProg Sh PZ[p]) (compactProg Sh PZ[p]) (routeRail X)
    (fun o => ((OT[p, hpos]).lookup o).getD [])
    (routeRailKeys_explicit X hT hprobes typed hlabels hLC hcaps hcups (routePortsOff X hT hprobes typed hlabels) hpos
      Sh) off hr

variable {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] [Fintype H]
  {TL : LiftedLetters RT (routeRd X).letters H} {A : H → Matrix RT.Reg RT.Reg (routeLetters X).K.K}
  {act : H → RT.Perms → RT.Perms} {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = (routeRd X).readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act (routeRd X).readerCount hreaders τ)

/-- **No slot of the split merged value of a key of the route whose pieces carry a rail is on the rails** (the
premise `hnr` of the den bridge, Lemma 14.37). -/
theorem routeDen_noRail {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (Sh : SharedPositions (routeRd X)) (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (len : ℕ → ℕ) (kk : ℕ)
    (turns : List (ℕ × DecoSel (routeRd X) ℕ)) (off : ℕ)
    (hr : (((OT[p, hpos]).lookup off).getD []).any (pieceHasRail (compactProg Sh PZ[p]) (routeRail X)) = true) :
    ∀ x, Sum.inl x ∈ slotDataM hτ pv (compactProg Sh PZ[p]) (normAt len kk
        (mergedOracle (compactProg Sh PZ[p]) pv (routeRail X) turns (fun o => ((OT[p, hpos]).lookup o).getD []) off)) →
      routeRail X x.1.1 = false :=
  noRailSlot_of_explicit hτ pv (compactProg Sh PZ[p]) len kk (routeRail X) turns _ off hr
    (routeRailKeys_explicit X hT hprobes typed hlabels hLC hcaps hcups (routePortsOff X hT hprobes typed hlabels) hpos
      Sh off hr)

/-- **At a key of the route whose pieces carry a rail the split merged value has the slots of the value of the
instrumented elimination off the rails** (the premise `hslR` of the den bridge, Lemma 14.37): the key is no read cup
and no read cap (`routeDen_railKinds`), so the split keeps its merged value, which has no reference, and the merged
value has those slots (`mergedSlotDataOff_railKey`, its pieces explicit hence pure). -/
theorem routeDen_slotsOff {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : TablePieces LO TS) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd) (tab : List (ℕ × ℕ))
    (stripL : ℕ → Bool) (trLabel : ℕ) (leaf : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (k : ℕ)
    (hr : (((OT[p, hpos]).lookup k).getD []).any
      (pieceHasRail (compactProg CRB[p, hpos, TP, ss, rd] PZ[p]) (routeRail X)) = true) :
    List.Forall₂ (SameSlotOff hτ (routeEx X).letterOf (routeRail X))
      (slotDataM hτ (groupWordValue (CRM[p, hpos, TP, ss, rd]).members.1 leaf)
        (compactProg CRB[p, hpos, TP, ss, rd] PZ[p])
        (normAt (compactProg CRB[p, hpos, TP, ss, rd] PZ[p]).len
          ((wordKinds stripL trLabel (routeExpr (DFW[p, hpos]).1 tab)).getD k 0)
          (mergedOracle (compactProg CRB[p, hpos, TP, ss, rd] PZ[p])
            (groupWordValue (CRM[p, hpos, TP, ss, rd]).members.1 leaf) (routeRail X)
            ((CRB[p, hpos, TP, ss, rd]).turns.map fun t => (t.1, t.2.shiftRefs (PZ[p]).length))
            (fun o => ((OT[p, hpos]).lookup o).getD []) k)))
      (slotDataM hτ (groupWordValue (CRM[p, hpos, TP, ss, rd]).members.1 leaf) PZ[p]
        ((((DFW[p, hpos]).2.2.1.lookup k).getD (.lit [])).map (AccTerm.eval leaf fun _ => 1))) := by
  have hexp := routeRailKeys_explicit X hT hprobes typed hlabels hLC hcaps hcups
    (routePortsOff X hT hprobes typed hlabels) hpos CRB[p, hpos, TP, ss, rd] k hr
  have hkd := routeDen_railKinds X hT hprobes typed hlabels hLC hcaps hcups hpos TP ss rd tab stripL trLabel k hr
  have hrefs := refs_mergedOracle_explicit (compactProg CRB[p, hpos, TP, ss, rd] PZ[p])
    (groupWordValue (CRM[p, hpos, TP, ss, rd]).members.1 leaf) (routeRail X)
    ((CRB[p, hpos, TP, ss, rd]).turns.map fun t => (t.1, t.2.shiftRefs (PZ[p]).length))
    (fun o => ((OT[p, hpos]).lookup o).getD []) k hr hexp
  rw [normAt_of_refs_nil _ hkd.1 hkd.2 hrefs]
  have hT' := respellState_terminal TT p hT hprobes
  have hB := baseFacts_route X hT hprobes typed hlabels hLC
  have hSF := startsFacts_route X hT hprobes typed hlabels hLC
  have hkeys := keys_fst_route X hT hprobes typed hlabels hLC hpos
  have hseg : ∀ v < (respellState p).1.2.2.length, ∀ r, (vertexAt (respellState p) v).1 = .inr r →
      ∀ a ∈ r.addresses, ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a)).length =
        ((respellState p).1.1.word a).length :=
    fun v hv r hr a ha => routeDeco_segs_length X hT hprobes typed hlabels (vertexAt_mem _ hv) hr ha
  have horig : (fun o => ((OT[p, hpos]).lookup o).getD []) k =
      (((FK[p, hpos]).2.2.1.lookup k).map OP[p, hpos]).getD [] := by
    simp only [lookup_map_snd]
  obtain ⟨σ, hσ⟩ := exists_value_of_railKey (X := routeEx X) (NT := (routeTableSide X).NT) (T := TT) (hpos := hpos)
    (transportLabel := TLab) (coreOf := CO) (listOne := LO) (tsrc := TS) (rail := routeRail X) (p := respellState p)
    (origT := fun o => ((OT[p, hpos]).lookup o).getD []) (off := k) hkeys horig hr
  erw [hσ, Option.getD_some]
  exact mergedSlotDataOff_railKey (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X) hpos TLab CO
    (routeChartL TT) LO TS (routeRail X) (respellState p) hτ hB
    (cutGraphCorrect_route X hT hprobes typed hlabels hLC hpos) (partnersClosed_route X hT hprobes typed hlabels hLC)
    hSF.ports hSF.rails (portsOff_route X hT') hseg (routeCut_endLetter_rail X hT hprobes)
    (routeCut_endLetter_off X hT hprobes) hkeys TP hss hrd (origT := fun o => ((OT[p, hpos]).lookup o).getD []) horig hσ
    (fun q hq => by
      obtain ⟨s, rfl⟩ := hexp q hq
      trivial) hr (routeEx X).letterOf leaf

/-- **At a key of the route without rails the split merged value has the slots of the value of the instrumented
elimination** (the premise `hsl` of the den bridge, Lemma 14.37): at a key of the elimination by
`mergedSlotData_railFree`, the split keeping the slots at a read cup, a read cap or a strip
(`slotDataM_replay_normAt_railFree`, when the merged value is along one path there (`hpk`) and the split value of a
read cup or a read cap reads the letter values of the merged value (`hcc`)); off the keys both values are empty. -/
theorem routeDen_slots {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (TP : TablePieces LO TS) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd) (kinds : List ℕ)
    (leaf : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (k : ℕ)
    (hpk : kinds.getD k 0 = 1 ∨ kinds.getD k 0 = 2 ∨ kinds.getD k 0 = 3 →
      PathTerm (mergedOracle (compactProg CRB[p, hpos, TP, ss, rd] PZ[p])
        (groupWordValue (CRM[p, hpos, TP, ss, rd]).members.1 leaf) (routeRail X)
        (compactTurns CRB[p, hpos, TP, ss, rd] (PZ[p]).length) (fun o => ((OT[p, hpos]).lookup o).getD []) k))
    (hcc : kinds.getD k 0 = 1 ∨ kinds.getD k 0 = 2 →
      PathTerm (normAt (compactProg CRB[p, hpos, TP, ss, rd] PZ[p]).len (kinds.getD k 0)
        (mergedOracle (compactProg CRB[p, hpos, TP, ss, rd] PZ[p])
          (groupWordValue (CRM[p, hpos, TP, ss, rd]).members.1 leaf) (routeRail X)
          (compactTurns CRB[p, hpos, TP, ss, rd] (PZ[p]).length) (fun o => ((OT[p, hpos]).lookup o).getD []) k)) ∧
      (expandM (compactProg CRB[p, hpos, TP, ss, rd] PZ[p])
        (normAt (compactProg CRB[p, hpos, TP, ss, rd] PZ[p]).len (kinds.getD k 0)
          (mergedOracle (compactProg CRB[p, hpos, TP, ss, rd] PZ[p])
            (groupWordValue (CRM[p, hpos, TP, ss, rd]).members.1 leaf) (routeRail X)
            (compactTurns CRB[p, hpos, TP, ss, rd] (PZ[p]).length)
            (fun o => ((OT[p, hpos]).lookup o).getD []) k))).map
          (letterValue (groupWordValue (CRM[p, hpos, TP, ss, rd]).members.1 leaf)) =
      (expandM (compactProg CRB[p, hpos, TP, ss, rd] PZ[p])
        (mergedOracle (compactProg CRB[p, hpos, TP, ss, rd] PZ[p])
          (groupWordValue (CRM[p, hpos, TP, ss, rd]).members.1 leaf) (routeRail X)
          (compactTurns CRB[p, hpos, TP, ss, rd] (PZ[p]).length)
          (fun o => ((OT[p, hpos]).lookup o).getD []) k)).map
          (letterValue (groupWordValue (CRM[p, hpos, TP, ss, rd]).members.1 leaf)))
    (hrf : (((OT[p, hpos]).lookup k).getD []).any
      (pieceHasRail (compactProg CRB[p, hpos, TP, ss, rd] PZ[p]) (routeRail X)) = false) :
    slotDataM hτ (groupWordValue (CRM[p, hpos, TP, ss, rd]).members.1 leaf) PZ[p]
        ((((DFW[p, hpos]).2.2.1.lookup k).getD (.lit [])).map (AccTerm.eval leaf fun _ => 1)) =
      slotDataM hτ (groupWordValue (CRM[p, hpos, TP, ss, rd]).members.1 leaf)
        (compactProg CRB[p, hpos, TP, ss, rd] PZ[p])
        (normAt (compactProg CRB[p, hpos, TP, ss, rd] PZ[p]).len (kinds.getD k 0)
          (mergedOracle (compactProg CRB[p, hpos, TP, ss, rd] PZ[p])
            (groupWordValue (CRM[p, hpos, TP, ss, rd]).members.1 leaf) (routeRail X)
            ((CRB[p, hpos, TP, ss, rd]).turns.map fun t => (t.1, t.2.shiftRefs (PZ[p]).length))
            (fun o => ((OT[p, hpos]).lookup o).getD []) k)) := by
  have hT' := respellState_terminal TT p hT hprobes
  have hB := baseFacts_route X hT hprobes typed hlabels hLC
  have hSF := startsFacts_route X hT hprobes typed hlabels hLC
  have hkeys := keys_fst_route X hT hprobes typed hlabels hLC hpos
  have hseg : ∀ v < (respellState p).1.2.2.length, ∀ r, (vertexAt (respellState p) v).1 = .inr r →
      ∀ a ∈ r.addresses, ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a)).length =
        ((respellState p).1.1.word a).length :=
    fun v hv r hr a ha => routeDeco_segs_length X hT hprobes typed hlabels (vertexAt_mem _ hv) hr ha
  have horig : (fun o => ((OT[p, hpos]).lookup o).getD []) k =
      (((FK[p, hpos]).2.2.1.lookup k).map OP[p, hpos]).getD [] := by
    simp only [lookup_map_snd]
  by_cases hmem : k ∈ (DFW[p, hpos]).2.2.1.map Prod.fst
  · obtain ⟨σ, hσ⟩ : ∃ σ, (DFW[p, hpos]).2.2.1.lookup k = some σ :=
      Option.ne_none_iff_exists'.mp (lookup_ne_none_of_mem hmem)
    by_cases hk : kinds.getD k 0 = 1 ∨ kinds.getD k 0 = 2 ∨ kinds.getD k 0 = 3
    · have a := slotDataM_replay_normAt_railFree (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X) hpos TLab CO
        (routeChartL TT) LO TS (routeRail X) (respellState p) hτ hB
        (cutGraphCorrect_route X hT hprobes typed hlabels hLC hpos)
        (partnersClosed_route X hT hprobes typed hlabels hLC) hSF.ports hSF.rails (portsOff_route X hT') hseg
        (routeCut_endLetter_rail X hT hprobes)
        (routeCut_endLetter_off X hT hprobes) hkeys TP hss hrd (origT := fun o => ((OT[p, hpos]).lookup o).getD [])
        horig hσ hrf leaf (kinds.getD k 0)
      exact a (hpk hk) hcc
    · simp only [not_or] at hk
      rw [normAt_of_ne _ hk.1 hk.2.1 hk.2.2, hσ, Option.getD_some]
      exact (mergedSlotData_railFree (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X) hpos TLab CO
        (routeChartL TT) LO TS (routeRail X) (respellState p) hτ hB
        (cutGraphCorrect_route X hT hprobes typed hlabels hLC hpos)
        (partnersClosed_route X hT hprobes typed hlabels hLC) hSF.ports hSF.rails (portsOff_route X hT') hseg
        (routeCut_endLetter_rail X hT hprobes)
        (routeCut_endLetter_off X hT hprobes) hkeys TP hss hrd (origT := fun o => ((OT[p, hpos]).lookup o).getD [])
        horig hσ hrf leaf).symm
  · obtain ⟨ht, ho⟩ := routeDen_offKeys X hT hprobes typed hlabels hLC hpos TP ss rd k hmem
    have hn : (DFW[p, hpos]).2.2.1.lookup k = none := lookup_eq_none_of_not_mem _ k hmem
    have hm : mergedOracle (compactProg CRB[p, hpos, TP, ss, rd] PZ[p])
        (groupWordValue (CRM[p, hpos, TP, ss, rd]).members.1 leaf) (routeRail X)
        ((CRB[p, hpos, TP, ss, rd]).turns.map fun t => (t.1, t.2.shiftRefs (PZ[p]).length))
        (fun o => ((OT[p, hpos]).lookup o).getD []) k = .lit [] := by
      have ht' : ((CRB[p, hpos, TP, ss, rd]).turns.map fun t => (t.1, t.2.shiftRefs (PZ[p]).length)).lookup k =
          none :=
        lookup_eq_none_of_not_mem _ k fun hk =>
          lookup_ne_none_of_mem (by simpa [List.map_map, Function.comp_def] using hk) ht
      simp only [mergedOracle, mergeKey, ht', ho, Option.getD_none, List.any_nil, Bool.false_eq_true, ↓reduceIte]
      rfl
    rw [hm, normAt_lit_nil, hn]
    rfl

/-- **At a key of the route without rails the value of the instrumented elimination is along one path when the split
merged value is** (the premise `hpR` of the den bridge): the two have the same slots (`hsl`), and the value of the
elimination has no repeated reference (`noDupRef_decoFinalW`). -/
theorem routeDen_pathTerm {p : MacroState} (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (leaf : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (Q : DecoProgram)
    (σN : DecoSel (routeRd X) (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) (k : ℕ) (hpN : PathTerm σN)
    (hsl : slotDataM hτ pv PZ[p] ((((DFW[p, hpos]).2.2.1.lookup k).getD (.lit [])).map
        (AccTerm.eval leaf fun _ => 1)) = slotDataM hτ pv Q σN) :
    PathTerm ((((DFW[p, hpos]).2.2.1.lookup k).getD (.lit [])).map (AccTerm.eval leaf fun _ => 1)) := by
  have hnd : NoDupRef ((((DFW[p, hpos]).2.2.1.lookup k).getD (.lit [])).map (AccTerm.eval leaf fun _ => 1)) := by
    cases hσ : (DFW[p, hpos]).2.2.1.lookup k with
    | none => trivial
    | some σ =>
        exact (noDupRef_map_iff _ σ).mpr (noDupRef_decoFinalW (routeEx X) (routeTableSide X).NT TT _ hpos TLab CO
          (routeRail X) hσ)
  exact pathTerm_of_sameSlots hτ pv hnd hpN hsl

end Route

end CutGraph

end SymPlGH.Record.Direct
