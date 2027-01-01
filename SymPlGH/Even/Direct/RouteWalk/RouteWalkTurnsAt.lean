module

public import SymPlGH.Even.Direct.DenCapRoute
public import SymPlGH.Even.Direct.DenCapTyped
public import SymPlGH.Even.Direct.DenRouteMoved
public import SymPlGH.Even.Direct.Elim.ElimValueTyped
public import SymPlGH.Even.Direct.Route.RouteFamInputs
public import SymPlGH.Even.Direct.Route.RouteFinalFlags
public import SymPlGH.Even.Direct.Route.RouteFramesFree
public import SymPlGH.Even.Direct.Lifted.LiftedLeafData
public import SymPlGH.Util.WithoutInfoTrees

/-!
# The turn tuple of the walk of an entry of the route at the data of the replay

See Lemma 14.37, the diagonal rule, Lemmas 14.36 and 14.37, at the typed datum of
Lemmas 13.25 and 14.37.

The start readers of the walk of an entry are those of the compiled state of the decorated replay
(`routeWalk_start`): moving the ports keeps the offsets of the variables (`routeStart_mapAddr`), and the marks of the
walk are those of the compiled state (`routeFamMarks_decoFinal`). So the twists `decoKappa` of the decorations at the
start readers of the compiled state type every node typed at the start readers of the walk. At the typed letters of
the route, the reading `D₀`, the twists `decoKappa`, the coded oracle table of the instrumented compiled expression read
at the leaves at the lifts of the replay and at frames at any twists `ν` (`codedTable_spec`, frame-free by
`nodeO_routeFinal_frames`), wherever the turn tuple of the replay is compatible it is the turn tuple of the walk
(`routeWalk_turnsAt`): `routeWalk_turns`, the replay values typed at the lifts of the walk by `routeWalk_htyR`.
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
local notation "𝐭𝐥" => routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)
without_info_trees
local notation "𝐥𝐨𝐓" => (routeTD X (routeTyping X)).lo
without_info_trees
local notation "𝐮𝐧" => routeUntyped X (routeTyping X)
without_info_trees
local notation "𝐡𝐜𝐔" => routeUntyped_readerCount X (routeTyping X) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
without_info_trees
local notation "𝐜𝐮𝐩" => routeLetterCup X
without_info_trees
local notation "𝐦𝐤" => (routeFamMarks X p, [])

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
local notation "STW" => routeStart 𝐋 (routeEx X) (eraseDecorated PF) CF 𝐦𝐤 (labelDefault (routeEx X) PF)
without_info_trees
local notation "WPW" => turnCoords (routeEx X) 𝐜𝐮𝐩 (eraseDecorated PF)
without_info_trees
local notation "LIW" =>
  slotLiftsC 𝐋 (routeEx X) (eraseDecorated PF) WPW (EvenProg.outPC 𝐋 (routeEx X) (eraseDecorated PF)) 1 CF
without_info_trees
local notation "LIR" =>
  slotLiftsC 𝐋 (routeEx X) WR (turnCoords (routeEx X) 𝐜𝐮𝐩 WR) (EvenProg.outPC 𝐋 (routeEx X) WR) 1 CR
without_info_trees
local notation "ORG" => fun o => ((OT).lookup o).getD []
without_info_trees
local notation "𝐬𝐭𝐑" => routeStart 𝐋 (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1
  (routeDecoFinal X hpos p).2 (labelDefault (routeEx X) PF)
without_info_trees
local notation "𝐊𝐙" => decoKappa 𝐋 (routeEx X).letterOf 𝐬𝐭𝐑 (fun h => (PVW h).right) PZ
without_info_trees
local notation "𝐋𝐑𝐆" => tdLeaf 𝐋 (routeSlotTwistR X) code (EvenProg.outPC 𝐋 (routeEx X) WR) CR Y
without_info_trees
local notation "𝐓𝐦𝐑" => codedTable (DFW).2.2.1
without_info_trees
local notation "𝐩𝐯𝐎" => codedValue (DFW).2.2.1 𝐋𝐑𝐆 (tdFrames 𝐋 (routeSlotTwistR X) ν)
without_info_trees
local notation "RV" => fun k => ((𝐓𝐦𝐑.lookup k).getD (.lit [])).map 𝐩𝐯𝐎
without_info_trees
local notation "MO" k:max => normAt (compactProg CRB PZ).len ((KD).getD k 0)
  (mergedOracle (compactProg CRB PZ) PVW (routeRail X) ((CRB).turns.map fun t => (t.1, t.2.shiftRefs (PZ).length))
    ORG k)

without_info_trees
local notation "MM" k:max => mergedOracle (compactProg CRB PZ) PVW (routeRail X)
  ((CRB).turns.map fun t => (t.1, t.2.shiftRefs (PZ).length)) ORG k
without_info_trees
local notation "TAU" k:max => (((CRB).turns.lookup k).getD (.lit []))
without_info_trees
local notation "AW" => decoAlg (typedDecoProgram 𝐋 (routeEx X).letterOf 𝐭𝐥 PF)
  (rwDT (routeTD X (routeTyping X)) 𝐟 𝐜 (routePerm X) (routeDatumAt X (routeTyping X))
    (routeTwist X (routeTyping X)) 𝔞 (𝐓₀).readerCount 𝐡𝐫 code (routeEx X) 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐜𝐔 (routeSlotTwistR X)
    PF CF 𝐦𝐤 (CRB).words D₀ Y)
without_info_trees
local notation "OW" => rwOr (routeTD X (routeTyping X)) 𝐟 𝐜 (routePerm X) (routeDatumAt X (routeTyping X))
  (routeTwist X (routeTyping X)) 𝔞 (𝐓₀).readerCount 𝐡𝐫 code (routeEx X) 𝐡𝐫 (routeSlotTwistR X) PF CF
  (normTurns (PF).len KD (routeMerged CRB PCW PHI (routeRail X) (CRB).turns OT).1)
  (routeMerged CRB PCW PHI (routeRail X) (CRB).turns OT).2 WPW Y
without_info_trees
local notation "AZ" => decoAlg (typedDecoProgram 𝐋 (routeEx X).letterOf 𝐭𝐥 PZ)
  (tdReading (D₀ Y) 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐜𝐔 (fun h => (PVW h).left) PZ 𝔞 𝐊𝐙)
without_info_trees
local notation "OZ" => tdOracleL 𝐋 (routeEx X).letterOf 𝐡𝐫 PZ (tableOracle 𝐓𝐦𝐑 fun m => (𝐩𝐯𝐎 m).left) LIR


/-- **The start readers of the walk of an entry of the route are those of the compiled state of the decorated
replay** (Lemmas 13.25 and 14.37): moving the ports of the compiled state to the compressed program keeps the offsets
of its variables (`routeStart_mapAddr` along `routeWalk_portsMoved`), the compiled state is the instrumented compiled
expression (`routeDecoFinal_fst_decoFinalW`), and the marks of the walk are those of the compiled state
(`routeFamMarks_decoFinal`). -/
theorem routeWalk_start {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (Sh : SharedPositions (routeRd X))
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (TL : LiftedLetters RT (routeRd X).letters H)
    (a₀ : ℕ × ℕ → Fin (routeRd X).letters) :
    routeStart TL (routeEx X) (eraseDecorated (compactProg Sh PCW)) (routeExpr (DFW).1 PHI) (routeFamMarks X p, []) a₀ =
      routeStart TL (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1 (routeDecoFinal X hpos p).2 a₀ := by
  rw [routeDecoFinal_fst_decoFinalW X hT hprobes typed hlabels hLC hpos]
  exact (routeStart_mapAddr TL (routeEx X) _ (routeWalk_portsMoved X hT hprobes typed hlabels hLC hpos hS Sh) _
    a₀).trans (routeStart_marks_fst TL (routeEx X) _ (routeFamMarks_decoFinal X p hpos) a₀)

/-- **The premises of `routeWalk_turnsAt` at the keys of the walk of an entry of the route**: the runs and the typing
of the merged values at the keys of the compiled state, the merged values along one path, the runs of the lifts along
their letters off the rails away from the island leaves, the runs of the lifts inside the references at the island
leaves, the used lifts at the keys with rails and the aligned midpoints at the read caps. -/
structure RouteWalkDenOpen (p : MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a) (TP : TablePieces LO TS)
    (ss : List CEnd) (rd : ℕ → ℕ → List (ℕ × ℕ)) (S : KeySLP) {d : ℕ} (code : (𝐓).Perms ↪ Fin d)
    (Y : List (Fin d)) (ν : ℕ → Equiv.Perm (ClassVariant D DL DR C)) : Prop where
  hrun : ∀ off, off ∈ (DFW).2.2.1.map Prod.fst → (KD).getD off 0 ≠ 1 → (KD).getD off 0 ≠ 2 →
    (KD).getD off 0 ≠ 3 → PiecesShort (routeEx X).letterOf (compactProg CRB PZ) ((ORG) off)
  hty : ∀ off, off ∈ (DFW).2.2.1.map Prod.fst →
    TypedSelM (routeSlotTwistR X) PVW (routeEx X).letterOf (compactProg CRB PZ) STW (MO off) ((LIW).getD off [])
  hpN : ∀ k, ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = false → PathTerm (MO k)
  hrunN : ∀ k J, CutGraph.WordNodeAt CF k J → leafFlagOf (leafOfCore CO) J = false →
    ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = false →
    RunsAlong 𝐋 ((LIW).getD k []) (decoSelLetters (routeEx X).letterOf (compactProg CRB PZ) (MO k))
  hleafR : ∀ k J, CutGraph.WordNodeAt CF k J → leafFlagOf (leafOfCore CO) J = true →
    ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = false →
    RunLiftsIn 𝐋 (routeEx X).letterOf (compactProg CRB PZ) (MO k) ((LIW).getD k []) ∧
      RunLiftsIn 𝐋 (routeEx X).letterOf PZ ((RV) k) ((LIW).getD k [])
  hliftsR : ∀ k, ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = true →
    usedLifts 𝐋 (routeEx X).letterOf (compactProg CRB PZ) (MO k) ((LIW).getD k []) =
      usedLifts 𝐋 (routeEx X).letterOf PZ ((RV) k) ((LIW).getD k [])
  hmid : ∀ k, (KD).getD k 0 = 2 → ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = false →
    2 * (((TAU k).refs.take (midRefs (CRB).extra.len (TAU k))).map fun r => (CRB).extra.len r.1).sum =
      ((TAU k).refs.map fun r => (CRB).extra.len r.1).sum
  hrunM : ∀ k, (KD).getD k 0 = 2 → ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = false →
    RunsAlong 𝐋 ((LIW).getD k []) (decoSelLetters (routeEx X).letterOf (compactProg CRB PZ) (MM k))

/-- **Wherever the turn tuple of the replay is compatible it is the turn tuple of the walk of the entry, at the data
of the replay** (Lemma 14.37, the diagonal rule, Lemmas 13.25, 14.36 and 14.37):
`routeWalk_turns` at the typed letters of the route (`routeWord_hlo`, `routeWord_hmate`, `routeWord_hdual`,
`routeWord_hsd`, `routeUntyped_lo`), its cups, the marks of the walk, the twists `decoKappa` of the decorations at the
start readers of the compiled state of the decorated replay (which are those of the walk, `routeWalk_start`;
`decoKappa_types`), the coded oracle table of the instrumented compiled expression read at the leaves at the lifts of
the replay and the frames at the twists `ν` (`codedTable_spec`; the table is frame-free, `nodeO_routeFinal_frames`),
the replay values being typed at the lifts of the walk (`routeWalk_htyR`). -/
theorem routeWalk_turnsAt {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hshp : routeShapes X p)
    (hcaps : PureCapsAt (routeRail X) p) (hcups : CupsOffAt (routeRail X) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd)
    {d : ℕ} (code : (𝐓).Perms ↪ Fin d) (D₀ : List (Fin d) → DecoReading (𝐓₀)) (Y : List (Fin d))
    (hstart : ∀ lab x, ((D₀ Y).start lab ((routeEx X).letterOf (dualLetter x))).val =
      ((D₀ Y).start lab ((routeEx X).letterOf x)).val)
    (ν : ℕ → Equiv.Perm (ClassVariant D DL DR C)) (O : RouteWalkDenOpen X p hpos TP ss rd S code Y ν)
    {Q : CExpr (𝐓₀).signature → (AW).Sel → Prop} (hfit : OracleFits WPW (AW) (OW) Q CF 0)
    (hrT : ∀ a, (𝐓).readerCount a ≤ d) (inProgram outP : CExpr (𝐓₀).signature → Equiv.Perm (ClassVariant D DL DR C))
    (couponOutL : Equiv.Perm (ClassVariant D DL DR C) → Fin (𝐓₀).signature.coupons → (𝐓).Perms →
      TSel (𝐓₀).readerCount → TSel (𝐓₀).readerCount)
    (carries : Fin (𝐓₀).signature.coupons → Bool)
    (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → Equiv.Perm (ClassVariant D DL DR C) → List (Fin d) →
      TSel (𝐓₀).readerCount → Prop)
    (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → Equiv.Perm (ClassVariant D DL DR C) → List (Fin d) →
      TSel (𝐓₀).readerCount → TSel (𝐓₀).readerCount)
    (ρ : Equiv.Perm (ClassVariant D DL DR C)) (y : List (Fin d)) (σ : TSel (𝐓₀).readerCount)
    (hc : (𝐋).StrandCompatibleCL 𝐡𝐫 code 𝔞 inProgram outP (routeEx X) WR 𝐜𝐮𝐩 couponOutL carries tabC tabF ρ CR y
      (oracleTurns hrT (AZ) (OZ) CR 0) σ) :
    oracleTurns hrT (AW) (OW) CF 0 = oracleTurns hrT (AZ) (OZ) CR 0 := by
  have hSTW : STW = 𝐬𝐭𝐑 :=
    routeWalk_start X hT hprobes typed hlabels hLC hpos hS CRB 𝐋 (labelDefault (routeEx X) PF)
  have hTmD : ∀ k, ((𝐓𝐦𝐑.lookup k).getD (.lit [])).map 𝐩𝐯𝐎 =
      (((DFW).2.2.1.lookup k).getD (.lit [])).map (AccTerm.eval (fun j => (⟨(LR j).1, (LR j).2⟩ : 𝐆)) fun _ => 1) :=
    fun k => (codedTable_spec (DFW) 𝐋𝐑𝐆 (tdFrames 𝐋 (routeSlotTwistR X) ν) k).trans
      (nodeO_routeFinal_frames X hT hprobes typed hlabels hLC hpos TLab CO 𝐋𝐑𝐆 _ (fun _ => 1) k)
  refine routeWalk_turns X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd code 𝐭𝐥 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐜𝐔
    (routeWord_hlo X) (routeWord_hmate X) (routeWord_hdual X) (routeWord_hsd X)
    (fun l a => routeUntyped_lo X (routeTyping X) _ _ (routePerm X) l a) 𝐜𝐮𝐩 𝐦𝐤 D₀ Y hstart 𝐓𝐦𝐑 𝐩𝐯𝐎 hTmD
    (fun i u h => ?_) O.hrun O.hty O.hpN O.hrunN O.hleafR
    (fun k _ => routeWalk_htyR X hT hprobes typed hlabels hLC hshp hcups hpos hS TP ss rd code Y 𝐓𝐦𝐑 𝐩𝐯𝐎 hTmD k)
    O.hliftsR O.hmid O.hrunM
    (fun k _ _ => routeWalk_htyR X hT hprobes typed hlabels hLC hshp hcups hpos hS TP ss rd code Y 𝐓𝐦𝐑 𝐩𝐯𝐎 hTmD k)
    hfit hrT inProgram outP couponOutL carries tabC tabF ρ y σ hc
  rw [hSTW] at h ⊢
  exact decoKappa_types 𝐋 (routeEx X).letterOf _ _ PZ i u h

end Route

end SymPlGH.Record.Direct
