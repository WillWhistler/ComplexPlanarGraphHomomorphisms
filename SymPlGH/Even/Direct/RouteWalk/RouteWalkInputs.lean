module

public import SymPlGH.Even.Direct.RouteWalk.RouteWalkTurnsAt
public import SymPlGH.Even.Direct.Route.RouteShapeAtRoute
public import SymPlGH.Even.Direct.Route.RouteSplitAligned
public import SymPlGH.Even.Direct.Cut.CutRailKeys
public import SymPlGH.Even.Direct.Route.RouteFamValues
public import SymPlGH.Even.Direct.Route.RouteBaseOracles
public import SymPlGH.Even.Direct.Route.RouteFamIr
public import SymPlGH.Even.Direct.InputsFramesFree
public import SymPlGH.Even.Direct.InputsReader
public import SymPlGH.Even.Direct.StretchPure

/-!
# The inputs of the transports of the walk of an entry of the route at the data of the replay

See Lemma 14.37 (the decorated input words of the transports; at the access to the word program the forward replay
keeps the origin and the transported position of every surviving old letter) and Lemma 14.36, at the typed datum of
Lemmas 13.25 and 14.37.

At a transport of the compiled expression of the decorated replay the input piece is the whole source word, which
carries no rail (`inputPieces_railFree`), and the value of the positions with sharing at the input is a reference to a
standalone node reading the source word (`inputs_build_portWord`). So the merged input value of the walk is the compact
input value, over the compressed program and over the replay program followed by the standalone nodes alike
(`termsAlong_compactValue`); over the second it has the slots of the input of the run of the elimination on the inputs
(`mergedInputSlotDataOff`, no letter of the standalone node being on the rails), which is free of frames
(`nodeO_inputsW_frames`). The input lifts of the walk are those of the replay (`routeFam_inLifts`). So the input oracle
of the base of the walk at a transport selects the word of the input of the replay read from the left lift of its
input (`routeWalk_inputsDen`), which is the reader of the inputs at the key (`routeWalk_inputs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph
open PlanarCounting.Statement (ExactFieldPresentation)

section Pieces

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **The pieces of a key without a rail are pure.** -/
theorem piecePure_of_railFree {P : DecoProgram} {rail : Letter → Bool} {pieces : List (KeyPiece R₀)}
    (h : pieces.any (pieceHasRail P rail) = false) : ∀ q ∈ pieces, PiecePure P rail q := by
  intro q hq
  have hq' := List.any_eq_false.mp h q hq
  rcases q with s | ⟨w, b, s, e, x⟩
  · exact absurd rfl hq'
  · refine ⟨false, fun t ht => ?_⟩
    cases hr : rail t.1 with
    | false => rfl
    | true =>
        refine absurd ?_ hq'
        exact List.any_eq_true.mpr ⟨t, ht, hr⟩

end Pieces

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

local notation "𝐭𝐥" => routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)
local notation "𝐥𝐨𝐓" => (routeTD X (routeTyping X)).lo
local notation "𝐮𝐧" => routeUntyped X (routeTyping X)
local notation "𝐡𝐜𝐔" => routeUntyped_readerCount X (routeTyping X) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
local notation "𝐦𝐤" => (routeFamMarks X p, [])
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
local notation "𝐜𝐝" => textLabelCode (routeTDatum X)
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
local notation "IPc" => inputPieces (routeTableSide X).NT (routeDeco X p) TLab (respellState p)
local notation "CRC" =>
  cutReadsOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) LO TS (respellState p)
    TP ss rd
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
local notation "IW" => inputsW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) TLab (respellState p)
local notation "LW" => liftLeaf 𝐋 𝐜𝐝 (EvenProg.outPC 𝐋 (routeEx X) (eraseDecorated PF)) CF Y
local notation "PVW" => pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (CRB).words LW
local notation "STW" => routeStart 𝐋 (routeEx X) (eraseDecorated PF) CF 𝐦𝐤 (labelDefault (routeEx X) PF)
local notation "𝐬𝐭𝐑" => routeStart 𝐋 (routeEx X) (routeDecoWords X p) (routeDecoFinal X hpos p).1.1
  (routeDecoFinal X hpos p).2 (labelDefault (routeEx X) PF)
local notation "𝐊𝐙" => decoKappa 𝐋 (routeEx X).letterOf 𝐬𝐭𝐑 (fun h => (PVW h).right) PZ
local notation "𝐋𝐑𝐆" => tdLeaf 𝐋 (routeSlotTwistR X) 𝐜𝐝 (EvenProg.outPC 𝐋 (routeEx X) WR) CR Y
local notation "OI" => routeInputOriginTable X p hpos
local notation "𝐈𝐄" => routeBaseIr X PF CF (routeFamInputMerged X p hpos CRC S) Y
local notation "AZ" => tdReading (D₀ Y) 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐜𝐔 (fun h => (PVW h).left) PZ 𝔞 𝐊𝐙
local notation "RWD" => rwDT (routeTD X (routeTyping X)) 𝐟 𝐜 (routePerm X) (routeDatumAt X (routeTyping X))
  (routeTwist X (routeTyping X)) 𝔞 (𝐓₀).readerCount 𝐡𝐫 𝐜𝐝 (routeEx X) 𝐥𝐨𝐓 𝐮𝐧 𝐡𝐜𝐔 (routeSlotTwistR X)
  PF CF 𝐦𝐤 (CRB).words D₀ Y

/-- **At a transport of the compiled expression of the decorated replay the input oracle of the base of the walk selects
the word of the input of the replay read from the left lift of its input** (Lemmas 13.25, 14.36 and 14.37): the input
piece of the transport is its whole source word, without a rail (`inputPieces_railFree`), and the value of the positions
with sharing there a reference to a standalone node reading the source word (`inputs_build_portWord`), so the merged
input value of the walk is the compact input value over the compressed program and over the replay program alike
(`termsAlong_compactValue`), typed at the input lift of the walk (`routeFam_typedMerged_full`); over the replay program
it has the slots of the input of the run of the elimination on the inputs off the rails (`mergedInputSlotDataOff`),
hence its slots, the standalone node carrying no rail letter; the input of the run on the inputs is free of frames
(`nodeO_inputsW_frames`); and the input lifts and the leaves of the walk are those of the replay (`routeFam_inLifts`,
`routeWalk_liftLeaf`). Then `den_typedSelZ_of_termsAlong_sameSlots`
applies. -/
theorem routeWalk_inputsDen {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hshp : routeShapes X p)
    (hcaps : PureCapsAt (routeRail X) p) (hcups : CupsOffAt (routeRail X) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd)
    (D₀ : List (Fin (textLabelCount (routeTDatum X))) → DecoReading (𝐓₀))
    (Y : List (Fin (textLabelCount (routeTDatum X)))) (ν : ℕ → Equiv.Perm (ClassVariant D DL DR C))
    {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) (eraseDecorated PF) CF = some (E, ps))
    {k : ℕ} {s₀ t₀ : ℕ × Bool} (hk : CutGraph.WordNodeAt CR k (.table TLab s₀ t₀)) :
    DecoSel.den (typedDecoProgram 𝐋 (routeEx X).letterOf 𝐭𝐥 PF) RWD (𝐈𝐄 k) =
      DecoSel.den (typedDecoProgram 𝐋 (routeEx X).letterOf 𝐭𝐥 PZ) AZ
        (typedSelZ 𝐋 (routeEx X).letterOf 𝐡𝐫 PZ
          ((nodeO 𝐋𝐑𝐆 (tdFrames 𝐋 (routeSlotTwistR X) ν) IW k).map fun x => x.left)
          (((inLiftsC (EvenProg.inPC 𝐋 (routeEx X) WR) (EvenProg.outPC 𝐋 (routeEx X) WR) 1 CR).getD k []).headD
            1)) := by
  -- the facts of the respelled terminal state
  have hT' := respellState_terminal TT p hT hprobes
  have hB := baseFacts_route X hT hprobes typed hlabels hLC
  have hC := cutGraphCorrect_route X hT hprobes typed hlabels hLC hpos
  have hSF := startsFacts_route X hT hprobes typed hlabels hLC
  have hpr := portsOff_route X hT'
  have hE' := partnersClosed_route X hT hprobes typed hlabels hLC
  have hseg : ∀ v < (respellState p).1.2.2.length, ∀ r, (vertexAt (respellState p) v).1 = .inr r →
      ∀ a ∈ r.addresses, ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a)).length =
        ((respellState p).1.1.word a).length :=
    fun v hv r hr a ha => routeDeco_segs_length X hT hprobes typed hlabels (vertexAt_mem _ hv) hr ha
  have hcoupon : ∀ v ∈ (respellState p).1.2.2, ∀ l, v.1 = .inl l → (routeTableSide X).NT.listOne l = false :=
    fun v hv l hl => (routeDeco_couponNodes X hT hprobes typed v hv l hl).1
  have hCRF : (FK).1 = CR := (finalExpr_route X hT hprobes typed hlabels hLC hpos).symm.trans
    (routeDecoFinalW_fst X hpos)
  -- the transport at the key: its owner, its source word and its input
  have hJk : CutGraph.WordNodeAt (FK).1 k (.table TLab s₀ t₀) := by rw [hCRF]; exact hk
  obtain ⟨v, k', r, s', t', hmem, hv, hvt, he, hs₀, hio, hkseg, hpc⟩ := transportKey_finalKt (routeEx X)
    (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) (respellState p) hcoupon hJk
  have hnd := (wordKeys_finalKt (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X)
    (respellState p)).1.2
  have hko := CutGraph.lookup_of_mem_nodup hnd hmem
  have hinK : k ∈ (inputsOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X)
      (respellState p)).map Prod.fst := by
    have e := map_fst_inputsOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X)
      (respellState p)
    exact (congrArg (fun l => k ∈ l) e).mpr (List.mem_filterMap.mpr ⟨_, hmem, by simp [hio]⟩)
  have hs'a : s' ∈ r.addresses := addresses_of_mem_leavesOf he s'
    (by simp [SymPlGH.Record.Direct.Expr.addresses])
  have hsrc := routeTransport_src_rail X hT typed hv hvt he
  have hfree := inputPieces_railFree (routeEx X) (routeTableSide X).NT TT hpos TLab CO LO TS (routeRail X)
    (respellState p) CRB hko hvt hs'a hpc hsrc
  obtain ⟨j, g, hjg, hpw⟩ := inputs_build_portWord (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X) hpos TLab
    CO (routeChartL TT) LO TS (routeRail X) (respellState p) hB hC hE' hSF.ports hSF.rails hpr hseg TP hss hrd hinK hko
    hvt hs'a hkseg hsrc
  replace hjg : (CRB).inputs.lookup k = _ := hjg
  -- the input of the replay at the key
  obtain ⟨σ, hσ⟩ : ∃ σ, (inputsOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X)
      (respellState p)).lookup k = some σ :=
    Option.ne_none_iff_exists'.mp (lookup_ne_none_of_mem hinK)
  have hσW : (IW).2.2.1.lookup k = some σ := by
    rw [← hσ]
    unfold inputsOf
    exact (lookup_filterMap_of_mem (inputOrigin (routeTableSide X).NT (routeDeco X p) TLab (respellState p))
      (fun o => (IW).2.2.1.lookup o) _ hnd hmem hio).symm
  -- the leaves of the walk are those of the replay, and the input of the replay is free of frames
  have hleaf : 𝐋𝐑𝐆 = fun j => (⟨(LW j).1, (LW j).2⟩ : 𝐆) := by
    funext i
    show (⟨_, _⟩ : 𝐆) = _
    rw [routeWalk_liftLeaf X hT hprobes typed hlabels hLC hpos hS CRB 𝐋 𝐜𝐝]
  have hRV : nodeO 𝐋𝐑𝐆 (tdFrames 𝐋 (routeSlotTwistR X) ν) IW k =
      σ.map (AccTerm.eval (fun j => (⟨(LW j).1, (LW j).2⟩ : 𝐆)) fun _ => 1) := by
    rw [nodeO_inputsW_frames (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X)
      (respellState p) hT' (routeDeco_laws X hT hprobes typed hlabels hLC).passage
      (memFramesEnter_route X hT hprobes typed hlabels) 𝐋𝐑𝐆 _ (fun _ => 1) k, hleaf]
    unfold nodeO
    rw [hσW]
    rfl
  -- the merged input values of the walk over the compressed program and over the replay program
  have hl := lookup_map_fst_self (fun o => (((FK).2.2.1.lookup o).map IPc).getD []) _ hinK
  have hMOI : ((moveOrigins PHI OI).lookup k).getD [] = routeMovedInputs X p hpos S k := by
    rw [moveOrigins, lookup_map_snd, show (OI).lookup k = _ from hl]
    rfl
  have hkF0 := wordNodeAt_mapAddr_of (fun q => (phiOf PHI q.1, q.2)) (DFW).1 k (.table TLab s₀ t₀)
    (by rw [routeDecoFinalW_fst X hpos]; exact hk)
  have hkF : CutGraph.WordNodeAt CF k (.table TLab (phiOf PHI s₀.1, s₀.2) (phiOf PHI t₀.1, t₀.2)) := hkF0
  have hTr := wordNodeAt_of_wordNodesFit 𝐋 (routeEx X) (eraseDecorated PF) _ CF 1 0
    (routeTransport_inputs X hT hprobes typed hlabels hLC hpos hS TP hss hrd 𝐋 1) k _ hkF
  simp only [Nat.zero_add] at hTr
  have hrfW : ∀ q ∈ routeMovedInputs X p hpos S k, pieceHasRail PF (routeRail X) q = false := by
    intro q hq
    have h := List.any_eq_false.mp (hTr _ _ _ rfl rfl).1 q (by rw [hMOI]; exact hq)
    simpa using h
  have hrfZ : ∀ q ∈ (((FK).2.2.1.lookup k).map IPc).getD [],
      pieceHasRail (compactProg CRB PZ) (routeRail X) q = false := by
    intro q hq
    exact Bool.eq_false_iff.mpr (List.any_eq_false.mp hfree q hq)
  have hMw : mergedOracle PF PVW (routeRail X) (compactInputs CRB (PCW).length) (routeMovedInputs X p hpos S) k =
      ((DecoSel.ref j g true).shiftRefs (PCW).length).map PVW := by
    rw [mergedOracle, mergeKey_of_railFree _ _ _ _ _ hrfW, lookup_compactInputs, hjg]
    rfl
  have hM₀ : mergedOracle (compactProg CRB PZ) PVW (routeRail X) (compactInputs CRB (PZ).length)
      (fun o => (((FK).2.2.1.lookup o).map IPc).getD []) k = ((DecoSel.ref j g true).shiftRefs (PZ).length).map PVW :=
        by
    erw [mergedOracle, mergeKey_of_railFree _ _ _ _ _ hrfZ, lookup_compactInputs, hjg]
    rfl
  have hTA : TermsAlong (compactProg CRB PZ) PF
      (((DecoSel.ref j g true : DecoSel (routeRd X) ℕ).shiftRefs (PZ).length).map PVW)
      (((DecoSel.ref j g true : DecoSel (routeRd X) ℕ).shiftRefs (PCW).length).map PVW) := by
    have h := termsAlong_compactValue CRB PZ PCW PVW ((CRB).inputs.lookup k)
    rw [hjg] at h
    exact h
  -- the input oracle of the walk is the typed merged input value from the input lift of the walk
  have hoff : ∀ (os : List (Equiv.Perm (ClassVariant D DL DR C))) (i : ℕ),
      ((os.map fun h => [h * 1]).getD i []).headD 1 = os.getD i 1 := by
    intro os i
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
    cases os[i]? with
    | none => rfl
    | some h => simp
  have hIE : 𝐈𝐄 k = typedSelZ 𝐋 (routeEx X).letterOf 𝐡𝐫 PF
      ((((DecoSel.ref j g true).shiftRefs (PCW).length).map PVW).map fun x => x.left)
      ((wordInOffsets 𝐋 (routeEx X) (eraseDecorated PF) CF).getD k 1) := by
    unfold routeBaseIr
    erw [mixSel_nil, lookup_map_snd]
    refine congrArg (fun σ => typedSelZ 𝐋 (routeEx X).letterOf 𝐡𝐫 PF σ
      ((wordInOffsets 𝐋 (routeEx X) (eraseDecorated PF) CF).getD k 1)) ?_
    have e1 : ∀ (o : Option (DecoSel (routeRd X) ℕ)) (val : ℕ → (𝐓).Perms),
        (o.map fun σ => σ.map val).getD (.lit []) = (o.getD (.lit [])).map val := by
      intro o val
      cases o <;> rfl
    rw [e1]
    show tableOracle (routeFamInputMerged X p hpos CRC S).1 _ k = _
    rw [tableOracle_routeMerged (routeSlotTwistR X).act (routeSlotTwistR X).mul CRB PCW PHI (routeRail X)
      (CRB).inputs OI LW (build_words_zero _) k]
    have e2 : mergedOracle PF PVW (routeRail X) ((CRB).inputs.map fun t => (t.1, t.2.shiftRefs (PCW).length))
        (fun o => ((moveOrigins PHI OI).lookup o).getD []) k =
        mergedOracle PF PVW (routeRail X) (compactInputs CRB (PCW).length) (routeMovedInputs X p hpos S) k := by
      simp only [mergedOracle]
      rw [hMOI]
      rfl
    rw [e2, hMw]
  -- the typing of the merged input value of the walk at the running lifts from the input lift
  have hlen : k < nWord CF := by
    rw [nWord_eq_wordCount]
    exact CutGraph.wordNodeAt_lt _ _ _ hkF
  have hTM := (routeFam_typedMerged_full X hT hprobes typed hlabels hLC hshp hcaps hcups hpos hS TP hss hrd
    (routeSlotTwistR X) (routeWord_hdual X) (routeWord_hlo X) (routeWord_hsd X) 𝐜𝐝 Y hE).2 k hlen
  rw [hMw, inLiftsC_eq 𝐋 (routeEx X) (eraseDecorated PF) 1 CF] at hTM
  have hty := typedSelM_ref_runLifts (routeSlotTwistR X) PVW PF STW (j + (PCW).length) (PVW g) true
    (hoff _ k) hTM
  -- the slots of the merged input value over the replay program are those of the input of the replay
  have hsl0 : List.Forall₂ (SameSlotOff (routeSlotTwistR X) (routeEx X).letterOf (routeRail X))
      (slotDataM (routeSlotTwistR X) PVW (compactProg CRB PZ) (((DecoSel.ref j g true).shiftRefs (PZ).length).map PVW))
      (slotDataM (routeSlotTwistR X) PVW PZ
        (σ.map (AccTerm.eval (fun j => (⟨(LW j).1, (LW j).2⟩ : 𝐆)) fun _ => 1))) := by
    rw [← hM₀]
    exact mergedInputSlotDataOff (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X) hpos TLab CO
      (routeChartL TT) LO TS (routeRail X) (respellState p) (routeSlotTwistR X) hB hC hE' hSF.ports hSF.rails hpr hseg
      (routeCut_endLetter_rail X hT hprobes) (routeCut_endLetter_off X hT hprobes) TP hss hrd
      (origI := fun o => (((FK).2.2.1.lookup o).map IPc).getD []) rfl hσ (piecePure_of_railFree hfree)
      (routeEx X).letterOf (fun j => (⟨(LW j).1, (LW j).2⟩ : 𝐆))
  have hQ : (routeDeco X p).raOf (respellState p) s' < (PZ).length :=
    raOf_lt_derivedDeco (routeTableSide X).NT _ (respellState p) s'
  have hwd : (WR).word ((routeDeco X p).raOf (respellState p) s') = (respellState p).1.1.word s' :=
    words_derivedRa _ (respellState p) (TrackW.mem_recipeAddrs_of_vertex (respellState p)
      (vertexAt_mem (respellState p) hv) hvt s' hs'a)
  have hword : ∀ u ∈ decoWordAt (compactProg CRB PZ) (j + (PZ).length) true, routeRail X u.1 = false := by
    intro u hu
    rw [compactProg, decoWordAt_append_shiftRefs] at hu
    have h1 : u.1 ∈ pw (eraseDecorated (CRB).extra) j false := by
      rw [pw_eraseDecorated, Bool.not_false]
      exact List.mem_map_of_mem hu
    erw [hpw] at h1
    have h2 : portWordAt (eraseDecorated (compactProg CRB PZ)) ((routeDeco X p).raOf (respellState p) s', false) =
        (respellState p).1.1.word s' := by
      simp only [portWordAt, Bool.false_eq_true, ↓reduceIte]
      rw [← word_eraseDecorated, compactProg, DecoProgram.word_append _ _ hQ]
      exact (word_eraseDecorated _ _).trans hwd
    erw [h2] at h1
    obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp h1
    have h3 := hsrc i hi
    rw [show Expr.letterOf (respellState p).1.1 (s', i) = ((respellState p).1.1.word s')[i] from
      List.getD_eq_getElem _ _ hi] at h3
    rw [← hie]
    exact h3
  have hsl := forall₂_sameSlot_of_off (routeSlotTwistR X) (routeEx X).letterOf (routeRail X) hsl0
    (slotDataM_ref_railFree (routeSlotTwistR X) PVW (compactProg CRB PZ) (routeRail X) (j + (PZ).length) (PVW g) true
      hword)
  -- the input lift of the walk is the input lift of the replay
  have hc := routeWalk_portsMoved X hT hprobes typed hlabels hLC hpos hS CRB
  rw [decoFinalW_fst_route X p hpos] at hc
  have hlift : (((inLiftsC (EvenProg.inPC 𝐋 (routeEx X) WR) (EvenProg.outPC 𝐋 (routeEx X) WR) 1 CR).getD k []).headD
      1) = (wordInOffsets 𝐋 (routeEx X) (eraseDecorated PF) CF).getD k 1 := by
    have h := routeFam_inLifts X hT hprobes typed hlabels hLC hpos PHI hc 𝐋
    rw [hCRF, inLiftsC_eq 𝐋 (routeEx X) (eraseDecorated PF) 1 CF] at h
    have h' : inLiftsC (EvenProg.inPC 𝐋 (routeEx X) WR) (EvenProg.outPC 𝐋 (routeEx X) WR) 1 CR =
        (wordInOffsets 𝐋 (routeEx X) (eraseDecorated PF) CF).map fun h => [h * 1] := h.symm
    rw [h']
    exact hoff _ k
  -- the twists of the decorations of the nodes
  have hSTW : STW = 𝐬𝐭𝐑 :=
    routeWalk_start X hT hprobes typed hlabels hLC hpos hS CRB 𝐋 (labelDefault (routeEx X) PF)
  have hκr : ∀ i u, TypesNode 𝐋 (routeEx X).letterOf STW (fun h => (PVW h).right) PZ i u →
      TypesNode 𝐋 (routeEx X).letterOf STW (fun h => (PVW h).right) PZ i (𝐊𝐙 i) := by
    intro i u h
    rw [hSTW] at h ⊢
    exact decoKappa_types 𝐋 (routeEx X).letterOf _ _ PZ i u h
  rw [hIE, hRV, hlift]
  exact den_typedSelZ_of_termsAlong_sameSlots (routeSlotTwistR X) PVW STW hpos (routeWord_hlo X) (routeWord_hmate X)
    (routeWord_hdual X) (routeWord_hsd X) (D₀ Y) 𝐮𝐧 𝐡𝐜𝐔
    (routeKappaL_types_pairValue 𝐋 (routeEx X) (eraseDecorated PF) 𝐜𝐝 (routeSlotTwistR X).act
      (routeSlotTwistR X).mul CF Y 𝐦𝐤 (CRB).words PF) hκr hTA hsl _ hty

/-- **At every transport of the compiled expression of the decorated replay the input oracle of the base of the walk
selects the word the reader of the inputs reads in the run of the elimination on the inputs**
(Lemmas 13.25 and 14.37): `routeWalk_inputsDen`, the reader of the inputs reading the typed value of
the key from the lift
of the inputs there (`nodeOL_typedInputReader`), for every reading of the members by the typed reading of the route. -/
theorem routeWalk_inputs {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hshp : routeShapes X p)
    (hcaps : PureCapsAt (routeRail X) p) (hcups : CupsOffAt (routeRail X) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd)
    (D₀ : List (Fin (textLabelCount (routeTDatum X))) → DecoReading (𝐓₀))
    (Y : List (Fin (textLabelCount (routeTDatum X)))) (ν : ℕ → Equiv.Perm (ClassVariant D DL DR C))
    {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) (eraseDecorated PF) CF = some (E, ps))
    (lo' : Letter → Fin (routeRd X).letters) (tl' : Letter → Equiv.Perm (ClassVariant D DL DR C) → Letter)
    (loT' : Letter → Fin (𝐓).letters) (pv' : ℕ → 𝐆) (D' : DecoReading (𝐓₀))
    (un' : Fin (𝐓).letters → Fin (𝐓₀).letters) (hc' : ∀ a, (𝐓₀).readerCount (un' a) = (𝐓).readerCount a)
    (P' : DecoProgram) (κ' : ℕ → Equiv.Perm (ClassVariant D DL DR C))
    {k : ℕ} {s₀ t₀ : ℕ × Bool} (hk : CutGraph.WordNodeAt CR k (.table TLab s₀ t₀)) :
    DecoSel.den (typedDecoProgram 𝐋 (routeEx X).letterOf 𝐭𝐥 PF) RWD (𝐈𝐄 k) =
      nodeOL (rdTD 𝐋 lo' tl' loT' (routeSlotTwistR X) pv' D' un' hc' P' κ') (EvenProg.outPC 𝐋 (routeEx X) WR)
        (typedInputReader 𝐋 (routeEx X).letterOf 𝐡𝐫 PZ (typedDecoProgram 𝐋 (routeEx X).letterOf 𝐭𝐥 PZ) AZ
          (EvenProg.inPC 𝐋 (routeEx X) WR) (rdTD 𝐋 lo' tl' loT' (routeSlotTwistR X) pv' D' un' hc' P' κ')
          fun x => x.left) 1 𝐋𝐑𝐆 (tdFrames 𝐋 (routeSlotTwistR X) ν) IW k := by
  have hlt : k < nWord (IW).1 := by
    rw [show (IW).1 = CR from finalW_fst _ _ _ _ _ _ _ _ _ _ _ _ _, nWord_eq_wordCount]
    exact CutGraph.wordNodeAt_lt _ _ _ hk
  erw [nodeOL_typedInputReader 𝐋 (routeEx X).letterOf 𝐡𝐫 PZ _ AZ (EvenProg.inPC 𝐋 (routeEx X) WR)
    (rdTD 𝐋 lo' tl' loT' (routeSlotTwistR X) pv' D' un' hc' P' κ') (fun x => x.left)
    (EvenProg.outPC 𝐋 (routeEx X) WR) 1 _ _ (IW) k hlt,
    show (IW).1 = CR from finalW_fst _ _ _ _ _ _ _ _ _ _ _ _ _]
  exact routeWalk_inputsDen X hT hprobes typed hlabels hLC hshp hcaps hcups hpos hS TP hss hrd D₀ Y ν hE hk

end Route

end SymPlGH.Record.Direct
