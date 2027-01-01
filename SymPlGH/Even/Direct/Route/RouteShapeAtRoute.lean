module

public import SymPlGH.Even.Direct.Route.RouteMidSpellRoute
public import SymPlGH.Even.Direct.Route.RouteInputShape
public import SymPlGH.Even.Direct.Route.RouteTokNamedAt
public import SymPlGH.Even.Direct.Route.RouteTransportKeys
public import SymPlGH.Even.Direct.Cut.CutRunLabels
public import SymPlGH.Even.Direct.RouteStrip.RouteStripKeysOne
public import SymPlGH.Even.Direct.Cut.CutTableShapes
public import SymPlGH.Even.Direct.Cut.CutKeySegsC
public import SymPlGH.Even.Direct.Cut.CutInputRoute

/-!
# The shapes of the oracle values of the walk of an entry of the route

Lemmas 14.36 and 14.37.

At the respelled terminal state of the route the values of the merged table of an entry, split by the kinds of the word
nodes, have the shapes of the oracle values at every word node of the expression of the entry (`routeShapeAt_route`):
at a read cup, and at a read cap off the rails, a cup or cap list spelling the port word (`routeMidSpell_route`), the
lifts of the turn coordinates running along its letters (`wordNodesFit_liftsAt_of_nodeLifts`), and at a transport the
input value of the merged table of the inputs a reference whose port word is the typed source port word
(`wordNodesFit_transport_of_inputs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CutGraph

section Route

open SymPlGH.Record.Direct.KeyRuns

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false in
local notation "TT" => routeTable X (routeTyping X)

set_option quotPrecheck false in
local notation "LO" => (routeTableSide X).NT.listOne

set_option quotPrecheck false in
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)

set_option quotPrecheck false in
local notation "TLab" => (routeTable X (routeTyping X)).transportLabel

set_option quotPrecheck false in
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel

set_option quotPrecheck false in
local notation "CRB[" p ", " hpos ", " TP ", " ss ", " rd "]" =>
  (cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
    (respellState p) TP ss rd).build

set_option quotPrecheck false in
local notation "PCW[" p ", " S "]" =>
  compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts

set_option quotPrecheck false in
local notation "PHI[" p ", " S "]" =>
  phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts

set_option quotPrecheck false in
local notation "PF[" p ", " hpos ", " TP ", " ss ", " rd ", " S "]" =>
  compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]

set_option quotPrecheck false in
local notation "CF[" p ", " hpos ", " S "]" =>
  routeExpr (decoFinalW (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (respellState p)).1 PHI[p, S]

set_option quotPrecheck false in
local notation "FKT[" p ", " hpos "]" =>
  finalKt (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (respellState p)

set_option quotPrecheck false in
local notation "MX[" p ", " hpos ", " TP ", " ss ", " rd ", " S "]" =>
  routeMerged CRB[p, hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X) (CRB[p, hpos, TP, ss, rd]).turns
    (routeOriginTable X p hpos)

set_option quotPrecheck false in
local notation "MI[" p ", " hpos ", " TP ", " ss ", " rd ", " S "]" =>
  routeMerged CRB[p, hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X) (CRB[p, hpos, TP, ss, rd]).inputs
    (routeInputOriginTable X p hpos)

/-- **At every transport of the expression of an entry of the route the moved input pieces carry no rail and the
compact input value is a reference to a standalone node reading the source port word** (Lemma 14.37;
the premises `htrFree` and `htrIn` of `routeShapeAt_route`): the transport sits at the input key of a transport coupon
of an owner (`transportKey_finalKt`), whose input piece is the whole source word, moved to the compressed program with
its word (`routePhiOfW_ports`), and the source word carries no rail (`inputPieces_railFree`); the value of the
positions with sharing at the input reads the source word (`inputs_build_portWord`), the port word moved with its
node (`portWordAt_compact_moved`). -/
theorem routeTransport_inputs {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd)
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (Tl : LiftedLetters RT (routeRd X).letters H)
    (ρ : H) :
    WordNodesFit Tl (routeEx X) (eraseDecorated PF[p, hpos, TP, ss, rd, S]) (fun _ J off =>
      ∀ l s t, J = .table l s t → l = TLab →
        (((moveOrigins PHI[p, S] (routeInputOriginTable X p hpos)).lookup off).getD []).any
          (pieceHasRail PF[p, hpos, TP, ss, rd, S] (routeRail X)) = false ∧
        ∃ j g b, (CRB[p, hpos, TP, ss, rd]).inputs.lookup off = some (.ref j g b) ∧
          pw (eraseDecorated (CRB[p, hpos, TP, ss, rd]).extra) j (!b) =
            portWordAt (eraseDecorated PF[p, hpos, TP, ss, rd, S]) s) ρ CF[p, hpos, S] 0 := by
  have hT' := respellState_terminal TT p hT hprobes
  have hB := baseFacts_route X hT hprobes typed hlabels hLC
  have hC := cutGraphCorrect_route X hT hprobes typed hlabels hLC hpos
  have hSF := startsFacts_route X hT hprobes typed hlabels hLC
  have hpr := portsOff_route X hT'
  have hE := partnersClosed_route X hT hprobes typed hlabels hLC
  have hseg : ∀ v < (respellState p).1.2.2.length, ∀ r, (vertexAt (respellState p) v).1 = .inr r →
      ∀ a ∈ r.addresses, ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a)).length =
        ((respellState p).1.1.word a).length :=
    fun v hv r hr a ha => routeDeco_segs_length X hT hprobes typed hlabels (vertexAt_mem _ hv) hr ha
  have hcoupon : ∀ v ∈ (respellState p).1.2.2, ∀ l, v.1 = .inl l → (routeTableSide X).NT.listOne l = false :=
    fun v hv l hl => (routeDeco_couponNodes X hT hprobes typed v hv l hl).1
  have hA := addrsIn_decoFinalW_derived (routeTableSide X).NT (fun _ => routeRecipeDatum X p) (respellState p)
    (routeEx X) TT hpos TLab CO (routeRail X) (routeTableSide_listOneNode X)
  have hPhi := fun a ha => routePhiOfW_ports X hT hprobes typed hlabels hLC hS a ha
  refine wordNodesFit_of_wordNodeAt Tl (routeEx X) _ (fun J off => ∀ l s t, J = .table l s t → l = TLab →
      (((moveOrigins PHI[p, S] (routeInputOriginTable X p hpos)).lookup off).getD []).any
        (pieceHasRail PF[p, hpos, TP, ss, rd, S] (routeRail X)) = false ∧
      ∃ j g b, (CRB[p, hpos, TP, ss, rd]).inputs.lookup off = some (.ref j g b) ∧
        pw (eraseDecorated (CRB[p, hpos, TP, ss, rd]).extra) j (!b) =
          portWordAt (eraseDecorated PF[p, hpos, TP, ss, rd, S]) s) _ ρ 0 fun off J hJ => ?_
  rw [Nat.zero_add]
  unfold routeExpr at hJ
  obtain ⟨J₀, hJ₀, rfl⟩ := wordNodeAt_mapAddr _ _ off J hJ
  intro l s t hJ' hl
  cases J₀ with
  | table l₀ s₀ t₀ =>
      simp only [CExpr.mapAddr, CExpr.table.injEq] at hJ'
      obtain ⟨rfl, rfl, rfl⟩ := hJ'
      subst hl
      have hAq := addrsIn_of_wordNodeAt _ off _ hA hJ₀
      have hJk : WordNodeAt FKT[p, hpos].1 off (.table TLab s₀ t₀) := by
        rw [← finalExpr_route X hT hprobes typed hlabels hLC hpos]
        exact hJ₀
      obtain ⟨v, k, r, s', t', hmem, hv, hvt, he, rfl, hio, hk, hpc⟩ := transportKey_finalKt (routeEx X)
        (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) (respellState p) hcoupon hJk
      have hinK : off ∈ (inputsOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X)
          (respellState p)).map Prod.fst := by
        rw [map_fst_inputsOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X)
          (respellState p)]
        exact List.mem_filterMap.mpr ⟨_, hmem, by simp [hio]⟩
      replace hpc : (passInputPieces (routeTableSide X).NT (routeDeco X p) TLab (respellState p) r 0).lookup k =
          some (.inr ((routeDeco X p).raOf (respellState p) s', true, 0,
            ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) s')).length, true)) := hpc
      have hko := CutGraph.lookup_of_mem_nodup (wordKeys_finalKt (routeEx X) (routeTableSide X).NT TT (routeDeco X p)
        hpos TLab CO (routeRail X) (respellState p)).1.2 hmem
      have hs'a : s' ∈ r.addresses := addresses_of_mem_leavesOf he s'
        (by simp [SymPlGH.Record.Direct.Expr.addresses])
      have hAs : RoutePortAddr (fun _ => routeRecipeDatum X p) (respellState p)
          ((routeDeco X p).raOf (respellState p) s') := hAq.1
      obtain ⟨hi, hj, hw⟩ := hPhi _ hAs
      refine ⟨?_, ?_⟩
      · -- the moved input piece is the whole source word, off the rails (`inputPieces_railFree`)
        have hfree := inputPieces_railFree (routeEx X) (routeTableSide X).NT TT hpos TLab CO LO TS (routeRail X)
          (respellState p) CRB[p, hpos, TP, ss, rd] hko hvt hs'a hpc (routeTransport_src_rail X hT typed hv hvt he)
        replace hfree : (((FKT[p, hpos].2.2.1.lookup off).map
            (inputPieces (routeTableSide X).NT (routeDeco X p) TLab (respellState p))).getD []).any
              (pieceHasRail (compactProg CRB[p, hpos, TP, ss, rd] ((routeDeco X p).prog (respellState p)))
                (routeRail X)) = false := hfree
        simp only [hko, Option.map_some, Option.getD_some, inputPieces, hvt, hpc, Option.toList, numberPieces,
          List.any_cons, List.any_nil, Bool.or_false, pieceHasRail] at hfree
        have hdw : decoWordAt PF[p, hpos, TP, ss, rd, S]
            (phiOf PHI[p, S] ((routeDeco X p).raOf (respellState p) s')) true =
              decoWordAt (compactProg CRB[p, hpos, TP, ss, rd] ((routeDeco X p).prog (respellState p)))
                ((routeDeco X p).raOf (respellState p) s') true :=
          (DecoProgram.word_append _ _ hj).trans (hw.trans (DecoProgram.word_append _ _ hi).symm)
        have hl := lookup_map_fst_self (fun o => ((FKT[p, hpos].2.2.1.lookup o).map
          (inputPieces (routeTableSide X).NT (routeDeco X p) TLab (respellState p))).getD []) _ hinK
        have hlist : ((moveOrigins PHI[p, S] (routeInputOriginTable X p hpos)).lookup off).getD [] =
            [.inr (phiOf PHI[p, S] ((routeDeco X p).raOf (respellState p) s'), true, 0,
              ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) s')).length,
                some 0)] := by
          rw [moveOrigins, lookup_map_snd, show (routeInputOriginTable X p hpos).lookup off = _ from hl]
          simp only [hko, Option.map_some, Option.getD_some, inputPieces, hvt, hpc, Option.toList, numberPieces]
          rfl
        rw [hlist]
        simp only [List.any_cons, List.any_nil, Bool.or_false]
        show railIn PF[p, hpos, TP, ss, rd, S] (routeRail X)
          (phiOf PHI[p, S] ((routeDeco X p).raOf (respellState p) s')) true 0
            ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) s')).length = false
        rw [railIn_letters, hdw, ← railIn_letters]
        exact hfree
      · -- the value at the input reads the source port word
        obtain ⟨j, g, hjg, hpw⟩ := inputs_build_portWord (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X)
          hpos TLab CO (routeChartL TT) LO TS (routeRail X) (respellState p) hB hC hE hSF.ports hSF.rails hpr hseg TP
          hss hrd hinK hko hvt hs'a hk (routeTransport_src_rail X hT typed hv hvt he)
        exact ⟨j, g, true, hjg, hpw.trans (portWordAt_compact_moved CRB[p, hpos, TP, ss, rd] hi hj hw false).symm⟩
  | identity _ => simp [CExpr.mapAddr] at hJ'
  | cup _ => simp [CExpr.mapAddr] at hJ'
  | cap _ => simp [CExpr.mapAddr] at hJ'
  | comp _ _ => exact absurd (isWordNode_of_wordNodeAt _ _ _ hJ₀) id
  | tensor _ _ => exact absurd (isWordNode_of_wordNodeAt _ _ _ hJ₀) id
  | occ _ => exact absurd (isWordNode_of_wordNodeAt _ _ _ hJ₀) id
  | read _ => exact absurd (isWordNode_of_wordNodeAt _ _ _ hJ₀) id
  | select _ => exact absurd (isWordNode_of_wordNodeAt _ _ _ hJ₀) id

/-- **The values of the merged table of an entry of the route have the shapes of the oracle values at every word
node** (Lemmas 14.36 and 14.37; `ShapeAt` at the merged table split by the kinds of the word nodes, the caps accepted
off the rails): at a read cup, and at a read cap off the rails, the keys of the merged value at its midpoint spell the
port word (`routeMidSpell_route`, the moved pieces pure by `routeMovedPieces_pure`), so the split value is a cup or
cap list spelling it (`wordNodesFit_shapeAt_of_spell`); the lifts of the turn coordinates run along its letters
(`wordNodesFit_liftsAt_of_nodeLifts`, from the lifts of the nodes `hnl`); at a transport the input value of the merged
table of the inputs, typed at the left lift of the input, is a reference whose port word is the typed source port word
(`wordNodesFit_transport_of_inputs`, from `htrFree` and `htrIn`). -/
theorem routeShapeAt_route {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd)
    {RT : RecordDatum (routeLetters X).K} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
    (Tl : LiftedLetters RT (routeRd X).letters H)
    {hreaders : ∀ l a, RT.readerCount (Tl.lo l a) = (routeRd X).readerCount a}
    {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} {act : H → RT.Perms → RT.Perms}
    (hact : ∀ t g, τ t * RT.slotSigma g = RT.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)
    (tl : Letter → H → Letter)
    (hmate : ∀ x, Tl.σ ((routeEx X).letterOf (dualLetter x)) = (Tl.σ ((routeEx X).letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (Tl.σ ((routeEx X).letterOf x) * l) = dualLetter (tl x l))
    (val : ℕ → RT.Perms) (leaf : ℕ → RT.Perms × H) (isLeaf : ℕ → Bool)
    (hlet : WordNodesFit Tl (routeEx X) (eraseDecorated PF[p, hpos, TP, ss, rd, S])
      (fun _ J off => NodeLetterFit (routeEx X) (eraseDecorated PF[p, hpos, TP, ss, rd, S])
        (turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated PF[p, hpos, TP, ss, rd, S]))
        (MX[p, hpos, TP, ss, rd, S]).1 PF[p, hpos, TP, ss, rd, S] J off) 1 CF[p, hpos, S] 0)
    (hnl : WordNodesFit Tl (routeEx X) (eraseDecorated PF[p, hpos, TP, ss, rd, S])
      (RouteNodeLifts Tl (routeEx X) (eraseDecorated PF[p, hpos, TP, ss, rd, S])
        (turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated PF[p, hpos, TP, ss, rd, S]))
        PF[p, hpos, TP, ss, rd, S] (MX[p, hpos, TP, ss, rd, S]).1 val isLeaf) 1 CF[p, hpos, S] 0)
    (htrFree : WordNodesFit Tl (routeEx X) (eraseDecorated PF[p, hpos, TP, ss, rd, S]) (fun _ J off =>
      ∀ l s t, J = .table l s t → l = TLab →
        (((moveOrigins PHI[p, S] (routeInputOriginTable X p hpos)).lookup off).getD []).any
          (pieceHasRail PF[p, hpos, TP, ss, rd, S] (routeRail X)) = false) 1 CF[p, hpos, S] 0)
    (htrIn : WordNodesFit Tl (routeEx X) (eraseDecorated PF[p, hpos, TP, ss, rd, S]) (fun _ J off =>
      ∀ l s t, J = .table l s t → l = TLab → ∃ j g b, (CRB[p, hpos, TP, ss, rd]).inputs.lookup off = some (.ref j g b) ∧
        pw (eraseDecorated (CRB[p, hpos, TP, ss, rd]).extra) j (!b) =
          portWordAt (eraseDecorated PF[p, hpos, TP, ss, rd, S]) s) 1 CF[p, hpos, S] 0) :
    WordNodesFit Tl (routeEx X) (eraseDecorated PF[p, hpos, TP, ss, rd, S])
      (ShapeAt (T := Tl) (routeEx X) tl PF[p, hpos, TP, ss, rd, S]
        (turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated PF[p, hpos, TP, ss, rd, S])) TLab
        (fun q => railWord (routeRail X) (portWordAt (eraseDecorated PF[p, hpos, TP, ss, rd, S]) q) = false)
        (tableOracle (normTurns PF[p, hpos, TP, ss, rd, S].len (wordKinds (routeStripL X) TLab CF[p, hpos, S])
          (MX[p, hpos, TP, ss, rd, S]).1) val)
        (fun off => tdOracleL Tl (routeEx X).letterOf hreaders PF[p, hpos, TP, ss, rd, S]
          (tableOracle (MI[p, hpos, TP, ss, rd, S]).1
            (fun m => (pairValue hact hmul (MI[p, hpos, TP, ss, rd, S]).2 leaf m).left))
          (inLiftsC (EvenProg.inPC Tl (routeEx X) (eraseDecorated PF[p, hpos, TP, ss, rd, S]))
            (EvenProg.outPC Tl (routeEx X) (eraseDecorated PF[p, hpos, TP, ss, rd, S])) 1 CF[p, hpos, S]) off))
      1 CF[p, hpos, S] 0 := by
  have hms := routeMidSpell_route X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd Tl 1
    (routeMovedPieces_pure X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP ss rd) hlet
  refine wordNodesFit_shapeAt_of_spell tl (routeEx X) TLab (routeStripL X)
    (turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated PF[p, hpos, TP, ss, rd, S])) PF[p, hpos, TP, ss, rd, S]
    (MX[p, hpos, TP, ss, rd, S]).1 val
    (fun q => railWord (routeRail X) (portWordAt (eraseDecorated PF[p, hpos, TP, ss, rd, S]) q) = false)
    (fun off => tdOracleL Tl (routeEx X).letterOf hreaders PF[p, hpos, TP, ss, rd, S]
      (tableOracle (MI[p, hpos, TP, ss, rd, S]).1
        (fun m => (pairValue hact hmul (MI[p, hpos, TP, ss, rd, S]).2 leaf m).left))
      (inLiftsC (EvenProg.inPC Tl (routeEx X) (eraseDecorated PF[p, hpos, TP, ss, rd, S]))
        (EvenProg.outPC Tl (routeEx X) (eraseDecorated PF[p, hpos, TP, ss, rd, S])) 1 CF[p, hpos, S]) off)
    CF[p, hpos, S]
    (WordNodesFit.mono (fun _ _ _ h => ⟨h.2.1, h.2.2.1⟩) 1 _ 0 hms)
    (wordNodesFit_liftsAt_of_nodeLifts (routeEx X) TLab (routeStripL X)
      (turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated PF[p, hpos, TP, ss, rd, S]))
      PF[p, hpos, TP, ss, rd, S] (MX[p, hpos, TP, ss, rd, S]).1 val isLeaf
      (fun q => railWord (routeRail X) (portWordAt (eraseDecorated PF[p, hpos, TP, ss, rd, S]) q) = false)
      CF[p, hpos, S] hnl
      (WordNodesFit.mono (fun _ _ _ h => ⟨h.2.2.2.1, h.2.2.2.2⟩) 1 _ 0 hms))
    (wordNodesFit_transport_of_inputs (hreaders := hreaders) hact hmul tl (routeEx X) hmate hdual TLab
      CRB[p, hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X) (routeInputOriginTable X p hpos) leaf
      (build_words_zero _) CF[p, hpos, S] htrFree htrIn)

/-- **The values of the merged table of an entry of the route have the shapes of the oracle values at every word node,
the transports included** (`routeShapeAt_route` with its transport premises from `routeTransport_inputs`). -/
theorem routeShapeAt_route_inputs {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd)
    {RT : RecordDatum (routeLetters X).K} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
    (Tl : LiftedLetters RT (routeRd X).letters H)
    {hreaders : ∀ l a, RT.readerCount (Tl.lo l a) = (routeRd X).readerCount a}
    {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} {act : H → RT.Perms → RT.Perms}
    (hact : ∀ t g, τ t * RT.slotSigma g = RT.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)
    (tl : Letter → H → Letter)
    (hmate : ∀ x, Tl.σ ((routeEx X).letterOf (dualLetter x)) = (Tl.σ ((routeEx X).letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (Tl.σ ((routeEx X).letterOf x) * l) = dualLetter (tl x l))
    (val : ℕ → RT.Perms) (leaf : ℕ → RT.Perms × H) (isLeaf : ℕ → Bool)
    (hlet : WordNodesFit Tl (routeEx X) (eraseDecorated PF[p, hpos, TP, ss, rd, S])
      (fun _ J off => NodeLetterFit (routeEx X) (eraseDecorated PF[p, hpos, TP, ss, rd, S])
        (turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated PF[p, hpos, TP, ss, rd, S]))
        (MX[p, hpos, TP, ss, rd, S]).1 PF[p, hpos, TP, ss, rd, S] J off) 1 CF[p, hpos, S] 0)
    (hnl : WordNodesFit Tl (routeEx X) (eraseDecorated PF[p, hpos, TP, ss, rd, S])
      (RouteNodeLifts Tl (routeEx X) (eraseDecorated PF[p, hpos, TP, ss, rd, S])
        (turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated PF[p, hpos, TP, ss, rd, S]))
        PF[p, hpos, TP, ss, rd, S] (MX[p, hpos, TP, ss, rd, S]).1 val isLeaf) 1 CF[p, hpos, S] 0) :
    WordNodesFit Tl (routeEx X) (eraseDecorated PF[p, hpos, TP, ss, rd, S])
      (ShapeAt (T := Tl) (routeEx X) tl PF[p, hpos, TP, ss, rd, S]
        (turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated PF[p, hpos, TP, ss, rd, S])) TLab
        (fun q => railWord (routeRail X) (portWordAt (eraseDecorated PF[p, hpos, TP, ss, rd, S]) q) = false)
        (tableOracle (normTurns PF[p, hpos, TP, ss, rd, S].len (wordKinds (routeStripL X) TLab CF[p, hpos, S])
          (MX[p, hpos, TP, ss, rd, S]).1) val)
        (fun off => tdOracleL Tl (routeEx X).letterOf hreaders PF[p, hpos, TP, ss, rd, S]
          (tableOracle (MI[p, hpos, TP, ss, rd, S]).1
            (fun m => (pairValue hact hmul (MI[p, hpos, TP, ss, rd, S]).2 leaf m).left))
          (inLiftsC (EvenProg.inPC Tl (routeEx X) (eraseDecorated PF[p, hpos, TP, ss, rd, S]))
            (EvenProg.outPC Tl (routeEx X) (eraseDecorated PF[p, hpos, TP, ss, rd, S])) 1 CF[p, hpos, S]) off))
      1 CF[p, hpos, S] 0 :=
  routeShapeAt_route X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd Tl hact hmul tl hmate hdual val
    leaf isLeaf hlet hnl
    (WordNodesFit.mono (fun _ _ _ h l s t hJ hl => (h l s t hJ hl).1) 1 _ 0
      (routeTransport_inputs X hT hprobes typed hlabels hLC hpos hS TP hss hrd Tl 1))
    (WordNodesFit.mono (fun _ _ _ h l s t hJ hl => (h l s t hJ hl).2) 1 _ 0
      (routeTransport_inputs X hT hprobes typed hlabels hLC hpos hS TP hss hrd Tl 1))

/-- **At every island strip of the expression of an entry of the route, off the transports, the merged value is one node
read forward and then backward** (the hypothesis `hkey` of `routeStripFits_of_stripOracle` at the strip labels of the
island cores, `coreStripL_routeCoreOf`; from `routeStripKey_fit_zero`). -/
theorem routeStripKey_route {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    (ss : List CEnd) (rd : ℕ → ℕ → List (ℕ × ℕ))
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (Tl : LiftedLetters RT (routeRd X).letters H) :
    WordNodesFit Tl (routeEx X) (eraseDecorated PF[p, hpos, TP, ss, rd, S]) (fun _ J off =>
      ∀ l a b, J = .table l a b → coreStripL CO l = true → l ≠ TLab →
        ∃ n x y, (((MX[p, hpos, TP, ss, rd, S]).1.lookup off).getD (.lit [])) = .cat (.ref n x true) (.ref n y false))
      1 CF[p, hpos, S] 0 :=
  WordNodesFit.mono (fun _ _ _ h l a b hJ hs hne => by
      rw [coreStripL_routeCoreOf] at hs
      obtain ⟨n, hn⟩ := h l a b hJ hs hne
      exact ⟨n, 0, 0, hn⟩) 1 _ 0
    (routeStripKey_fit_zero X hT hprobes typed hlabels hLC hcaps hcups hpos hS LO TS TP ss rd
      (routeOriginTable X p hpos) rfl Tl (routeEx X) (eraseDecorated PF[p, hpos, TP, ss, rd, S]) 1)

/-- **The ports of the expression of an entry of the route lie at named addresses of the compressed program**
(Lemma 14.36; the hypothesis `hc` of the readings of the island cores): at the respelled terminal state the
ribbon words and the words of the owners carry names of the key data (`routeNamed_terminal`), so every port of the
instrumented compiled expression does (`addrsIn_decoFinalW_named`), and the address map moves it to a node of the
compressed program with its word (`routePhiOfW_ports`; `addrsIn_routeExpr_named`). -/
theorem routeExpr_addrsIn_named {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S)
    (Sh : SharedPositions (routeRd X)) :
    CExpr.AddrsIn (NamedW (routeKeyData X (routeTyping X)).names (eraseDecorated (compactProg Sh PCW[p, S])))
      CF[p, hpos, S] := by
  obtain ⟨hhist, hrib, hrec⟩ := routeNamed_terminal X (routeTyping X) (respellState_terminal TT p hT hprobes)
  exact addrsIn_routeExpr_named (routeTableSide X).NT (dd := fun _ => routeRecipeDatum X p)
    (p := respellState p)
    (names := (routeKeyData X (routeTyping X)).names) (routeEx X) TT hpos TLab CO (routeRail X)
    (routeTableSide_listOneNode X) hhist hrib hrec Sh
    (fun a ha => routePhiOfW_ports X hT hprobes typed hlabels hLC hS a ha)

end Route

end SymPlGH.Record.Direct
