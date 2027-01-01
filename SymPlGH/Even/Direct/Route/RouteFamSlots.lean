module

public import SymPlGH.Even.Direct.Cut.CutRailKeys
public import SymPlGH.Even.Direct.Route.RouteMovedPure
public import SymPlGH.Even.Direct.Route.RouteBlocksAligned
public import SymPlGH.Even.Direct.Route.RouteMergedBuild
public import SymPlGH.Even.Direct.Leaf.LeafBorn
public import SymPlGH.Even.Direct.Cut.CutTableShapes
public import SymPlGH.Even.Direct.Route.RouteFamMarks
public import SymPlGH.Even.Direct.Route.RouteCutRailsOff

/-!
# The rail keys of the merged values of the route at the data of a state

Lemmas 14.34 and 14.37 (the positions with sharing read off the values of the cut graph, the
rails put back into the values of the keys), at the typed datum of Lemma 14.24.

At the respelled terminal state of the route, the pieces of the origins of the keys, moved by the address map with the
pieces, sit at nodes of the compressed program with the words of their nodes in the decorated replay and fit in them
(`routeOrigin_movedFits`). So at a straight-line program of the keys of the recipe words and the reads of the cut
graph, every rail key of the merged table over the compressed program has the slot data of the value of the
instrumented elimination over the decorated replay off the rails (`routeFam_hslotsT`, the hypothesis `hslotsT` of
`routeTypedMerged_build`), and the blocks off the rails of its stretches read the letters of the stretches
(`routeFam_hblkT`, the hypothesis `hblkT`); the stretches of its pieces lie in the compressed program
(`routeFam_hwT`, the hypothesis `hwT`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted SymPlGH.Algorithm.Bands
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Conditions at the word nodes of an expression with its addresses moved -/

section Nodes

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws ws' : WordProgram)

/-- **A condition at the word nodes not reading the lifts passes to the expression with its addresses moved**, when
it passes from every word node to the node with its addresses moved. -/
theorem wordNodesFit_mapAddr {Q Q' : CExpr R₀.signature → ℕ → Prop} (f : ℕ × Bool → ℕ × Bool)
    (h : ∀ J o, Q J o → Q' (J.mapAddr f) o) :
    ∀ (ρ ρ' : H) (c : CExpr R₀.signature) (off : ℕ), WordNodesFit T X ws (fun _ J o => Q J o) ρ c off →
      WordNodesFit T X ws' (fun _ J o => Q' J o) ρ' (c.mapAddr f) off
  | ρ, ρ', .comp a b, off, hc => by
      refine ⟨wordNodesFit_mapAddr f h ρ ρ' a off hc.1, ?_⟩
      rw [nWord_mapAddr]
      exact wordNodesFit_mapAddr f h ρ ρ' b _ hc.2
  | ρ, ρ', .tensor a b, off, hc => by
      refine ⟨wordNodesFit_mapAddr f h _ _ a off hc.1, ?_⟩
      rw [nWord_mapAddr]
      exact wordNodesFit_mapAddr f h ρ ρ' b _ hc.2
  | _, _, .table _ _ _, off, hc => h _ off hc
  | _, _, .identity _, off, hc => h _ off hc
  | _, _, .cup _, off, hc => h _ off hc
  | _, _, .cap _, off, hc => h _ off hc
  | _, _, .occ _, _, _ => trivial
  | _, _, .read _, _, _ => trivial
  | _, _, .select _, _, _ => trivial

end Nodes

namespace CutGraph

/-! ## Moved tables of origins -/

section Moves

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **A moved stretch reads the same letters** over the program it is moved to, with standalone nodes after it. -/
theorem pieceLetters_moved (S : SharedPositions R₀) (P₀ Pc : DecoProgram) (ψ : ℕ → ℕ) (lo : Letter → Fin R₀.letters)
    {w : ℕ} {b : Bool} {s e : ℕ} (x : Option ℕ) (hlt : ψ w < Pc.length) (hw : Pc.word (ψ w) = P₀.word w)
    (he : e ≤ (decoWordAt P₀ w b).length) :
    pieceLetters lo (compactProg S Pc) (movePiece ψ (.inr (w, b, s, e, x))) =
      pieceLetters lo (compactProg S P₀) (.inr (w, b, s, e, x)) := by
  show ((((decoWordAt (compactProg S Pc) (ψ w) b).map Prod.fst).map lo).drop s).take (e - s) =
    ((((decoWordAt (compactProg S P₀) w b).map Prod.fst).map lo).drop s).take (e - s)
  simp only [← List.map_drop, ← List.map_take]
  rw [stretch_moved S P₀ Pc ψ hlt hw he]

/-- **The pieces at a key of a moved table of origins are the pieces of the table moved.** -/
theorem lookup_getD_moveOrigins (tab : List (ℕ × ℕ)) (off : ℕ) :
    ∀ origs : List (ℕ × List (KeyPiece R₀)),
      ((moveOrigins tab origs).lookup off).getD [] = ((origs.lookup off).getD []).map (movePiece (KeyRuns.phiOf tab))
  | [] => rfl
  | t :: ts => by
      by_cases h : off = t.1
      · subst h
        simp [moveOrigins, List.lookup]
      · have hb : (off == t.1) = false := beq_false_of_ne h
        have ih := lookup_getD_moveOrigins tab off ts
        simp only [moveOrigins, List.map_cons, List.lookup, hb] at ih ⊢
        exact ih

end Moves

/-! ## The route -/

section Route

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Record.Direct.KeyRuns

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
local notation "CRT[" p ", " hpos ", " TP ", " ss ", " rd "]" =>
  cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
    (respellState p) TP ss rd

set_option quotPrecheck false in
local notation "PCW[" p ", " S "]" =>
  compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts

set_option quotPrecheck false in
local notation "PHI[" p ", " S "]" =>
  phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts

set_option quotPrecheck false in
local notation "FK[" p ", " hpos "]" =>
  finalKt (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (respellState p)

set_option quotPrecheck false in
local notation "OP[" p ", " hpos "]" =>
  originPieces (routeEx X) (routeTableSide X).NT (routeDeco X p) hpos (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (respellState p)

/-- **The origins of the route moved by the address map with the pieces**: the table of origins of the keys of the
route with its pieces moved to the compressed program. -/
abbrev routeMovedOrigins (p : MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a) (S : KeySLP) (off : ℕ) :
    List (KeyPiece (routeRd X)) :=
  ((moveOrigins PHI[p, S] (routeOriginTable X p hpos)).lookup off).getD []

/-- **The pieces of the route moved to the compressed program are those of the origin of the key, moved.** -/
theorem routeMovedOrigins_eq (p : MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a) (S : KeySLP) (off : ℕ) :
    routeMovedOrigins X p hpos S off =
      ((((FK[p, hpos]).2.2.1.lookup off).map OP[p, hpos]).getD []).map (movePiece (phiOf PHI[p, S])) := by
  rw [routeMovedOrigins, lookup_getD_moveOrigins]
  exact congrArg (fun l => (Option.getD l []).map (movePiece (phiOf PHI[p, S])))
    (lookup_map_snd OP[p, hpos] off (FK[p, hpos]).2.2.1)

/-- **The pieces of every origin of the route move to nodes of the compressed program with their words and fit in
them** (Lemma 14.34): at the respelled terminal state the stretch of a piece reads a live node, a port wrapper or a
recipe word, which the address map with the pieces carries to a node of the compressed program with the same decorated
word (`routePhiOfW_origins`), and the stretch fits in the word of its node (`originPieces_fits`). -/
theorem routeOrigin_movedFits {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (o : KeyOrigin) :
    MovedFits ((routeDeco X p).prog (respellState p)) PCW[p, S] (phiOf PHI[p, S]) (OP[p, hpos] o) := by
  have hT' := respellState_terminal TT p hT hprobes
  have hB := baseFacts_route X hT hprobes typed hlabels hLC
  have hSF := startsFacts_route X hT hprobes typed hlabels hLC
  have hpr := portsOff_route X hT'
  intro w b s e x h
  have hl := routePhiOfW_origins X hT hprobes typed hlabels hLC hS [(0, OP[p, hpos] o)]
    (fun off w' b' s' e' y hm => by
      obtain ⟨t, ht, hmt⟩ := mem_of_mem_lookup_getD hm
      rw [List.mem_singleton] at ht
      subst ht
      rcases originPieces_live (routeEx X) (routeTableSide X).NT (routeDeco X p) hpos TLab CO (routeRail X)
        (respellState p) o hmt with ⟨_, _, q', _, rfl⟩ | ⟨_, _, _, t', _, rfl⟩
      · exact Or.inl ⟨q'.1, rfl⟩
      · exact Or.inr ⟨t', rfl⟩) 0 w b s e x (by simpa [List.lookup] using h)
  exact ⟨hl.1, hl.2, originPieces_fits (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X) hpos TLab CO
    (routeChartL TT) LO TS (routeRail X) (respellState p) hB hSF.rails hpr o _ h⟩

/-- **The pieces at every key of the route move to the compressed program with their words** (`MovedFits` at the
pieces of the origin of every key). -/
theorem routeKeys_movedFits {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (off : ℕ) :
    MovedFits ((routeDeco X p).prog (respellState p)) PCW[p, S] (phiOf PHI[p, S])
      ((((FK[p, hpos]).2.2.1.lookup off).map OP[p, hpos]).getD []) := by
  cases ((FK[p, hpos]).2.2.1.lookup off) with
  | none =>
      intro w b s e x h
      simp at h
  | some o => exact routeOrigin_movedFits X hT hprobes typed hlabels hLC hpos hS o

/-- **The moved pieces of the route are pure** over the compact program of any positions with sharing after the
compressed program (`routeMovedOrigins_pure`). -/
theorem routeMovedOrigins_pieces_pure {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S)
    (Sh : SharedPositions (routeRd X)) :
    ∀ off, ∀ q ∈ routeMovedOrigins X p hpos S off, PiecePure (compactProg Sh PCW[p, S]) (routeRail X) q := by
  intro off q hq
  obtain ⟨x, hx, hqx⟩ := mem_of_mem_lookup_getD hq
  refine routeMovedOrigins_pure X hT hprobes typed hlabels hcaps hcups hpos Sh PCW[p, S] (phiOf PHI[p, S])
    (movePiece (phiOf PHI[p, S])) (fun _ => rfl) (fun _ _ _ _ _ => rfl) (origs := routeOriginTable X p hpos)
    (fun y hy => ?_) (fun y hy w b s e i hm => ?_) x hx q hqx
  · obtain ⟨t, -, rfl⟩ := List.mem_map.mp hy
    exact ⟨t.2, rfl⟩
  · obtain ⟨t, -, rfl⟩ := List.mem_map.mp hy
    have h := routeOrigin_movedFits X hT hprobes typed hlabels hLC hpos hS t.2 w b s e i hm
    exact ⟨h.1, h.2.1⟩

/-- **The stretches of the moved pieces of the route lie in the compressed program** (the hypotheses `hwT` of
`routeTypedMerged_build`, at every key). -/
theorem routeFam_hwT {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) :
    ∀ off w b s e x, (.inr (w, b, s, e, x) : KeyPiece (routeRd X)) ∈ routeMovedOrigins X p hpos S off →
      w < PCW[p, S].length := by
  intro off w b s e x h
  rw [routeMovedOrigins_eq] at h
  obtain ⟨q', hq', hmv⟩ := List.mem_map.mp h
  rcases q' with s₀ | ⟨w', b', s', e', x'⟩
  · simp [movePiece] at hmv
  · simp only [movePiece, Sum.inr.injEq, Prod.mk.injEq] at hmv
    obtain ⟨rfl, -⟩ := hmv
    exact (routeKeys_movedFits X hT hprobes typed hlabels hLC hpos hS off w' b' s' e' x' hq').1

/-- **Every rail key of the merged table of the route has the slot data of the value of the instrumented elimination
off the rails and its datum letters on the rails** (Lemma 14.37; the hypothesis `hslotsT` of
`routeTypedMerged_build` at the route, the program of the values of the elimination being the decorated replay):
`mergedSlotsOff_moved` at the respelled terminal state, the pieces of the origins moved to the compressed program by
the address map with the pieces (`routeMovedOrigins_eq`, `routeKeys_movedFits`) and pure there
(`routeMovedOrigins_pieces_pure`). -/
theorem routeFam_hslotsT {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd)
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] [Fintype H]
    {TL : LiftedLetters RT (routeRd X).letters H} {A : H → Matrix RT.Reg RT.Reg (routeLetters X).K.K}
    {act : H → RT.Perms → RT.Perms} {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = (routeRd X).readerCount a}
    {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act (routeRd X).readerCount hreaders τ)
    (leaf : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) :
    ∀ off, (routeMovedOrigins X p hpos S off).any
        (pieceHasRail (compactProg (CRT[p, hpos, TP, ss, rd]).build PCW[p, S]) (routeRail X)) = true →
      List.Forall₂ (SameSlotOff hτ (routeEx X).letterOf (routeRail X))
        (slotDataM hτ (groupWordValue (CRT[p, hpos, TP, ss, rd]).members.1 leaf)
          (compactProg (CRT[p, hpos, TP, ss, rd]).build PCW[p, S])
          (mergedOracle (compactProg (CRT[p, hpos, TP, ss, rd]).build PCW[p, S])
            (groupWordValue (CRT[p, hpos, TP, ss, rd]).members.1 leaf) (routeRail X)
            (compactTurns (CRT[p, hpos, TP, ss, rd]).build PCW[p, S].length) (routeMovedOrigins X p hpos S) off))
        (slotDataM hτ (groupWordValue (CRT[p, hpos, TP, ss, rd]).members.1 leaf)
          ((routeDeco X p).prog (respellState p))
          ((((decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X)
            (respellState p)).2.2.1.lookup off).getD (.lit [])).map (AccTerm.eval leaf (fun _ => 1)))) := by
  intro off hra
  have hT' := respellState_terminal TT p hT hprobes
  have hB := baseFacts_route X hT hprobes typed hlabels hLC
  have hSF := startsFacts_route X hT hprobes typed hlabels hLC
  have hseg : ∀ v < (respellState p).1.2.2.length, ∀ r, (vertexAt (respellState p) v).1 = .inr r →
      ∀ a ∈ r.addresses, ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a)).length =
        ((respellState p).1.1.word a).length :=
    fun v hv r hr a ha => routeDeco_segs_length X hT hprobes typed hlabels (vertexAt_mem _ hv) hr ha
  exact mergedSlotsOff_moved (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X) hpos TLab CO (routeChartL TT)
    LO TS (routeRail X) (respellState p) hτ hB (cutGraphCorrect_route X hT hprobes typed hlabels hLC hpos)
    (partnersClosed_route X hT hprobes typed hlabels hLC) hSF.ports hSF.rails (portsOff_route X hT') hseg
    (routeCut_endLetter_rail X hT hprobes) (routeCut_endLetter_off X hT hprobes)
    (keys_fst_route X hT hprobes typed hlabels hLC hpos) TP hss hrd (Pc := PCW[p, S]) (ψ := phiOf PHI[p, S])
    (origT := routeMovedOrigins X p hpos S) (routeMovedOrigins_eq X p hpos S)
    (routeKeys_movedFits X hT hprobes typed hlabels hLC hpos hS)
    (routeMovedOrigins_pieces_pure X hT hprobes typed hlabels hLC hcaps hcups hpos hS _) leaf off hra

/-- **At every key of the merged table of the route with a rail the blocks off the rails read the letters of the
stretches** (Lemmas 14.34 and 14.37; the hypothesis `hblkT` of `routeTypedMerged_build` at the route): at a key of the
instrumented elimination by `routeBlocksAligned`; off the keys the table of origins holds no piece. -/
theorem routeFam_hblkT {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd) :
    ∀ o, MergedBlocks (X := routeEx X) (compactProg (CRT[p, hpos, TP, ss, rd]).build PCW[p, S]) (routeRail X)
      (compactTurns (CRT[p, hpos, TP, ss, rd]).build PCW[p, S].length) (routeMovedOrigins X p hpos S) o := by
  intro o hra
  by_cases hk : o ∈ (decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X)
      (respellState p)).2.2.1.map Prod.fst
  · exact routeBlocksAligned X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd o hk hra
  · exfalso
    have hkeys := keys_fst_route X hT hprobes typed hlabels hLC hpos
    rw [hkeys] at hk
    have hnone : (FK[p, hpos]).2.2.1.lookup o = none := by
      cases hl : (FK[p, hpos]).2.2.1.lookup o with
      | none => rfl
      | some σ =>
          exact absurd (mem_map_fst_of_lookup hl) hk
    rw [routeMovedOrigins_eq, hnone] at hra
    simp at hra

/-- **The expression of the walk of the route is the final expression of the tracking elimination with its ports
moved by the address map with the pieces** (`routeExpr_decoFinalW`, `decoFinalW_fst_route`, `finalExpr_route`). -/
theorem routeExpr_finalKt {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (tab : List (ℕ × ℕ)) :
    routeExpr (decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X)
        (respellState p)).1 tab =
      (FK[p, hpos]).1.mapAddr fun q => (phiOf tab q.1, q.2) := by
  rw [routeExpr_decoFinalW X p hpos tab, ← decoFinalW_fst_route X p hpos, finalExpr_route X hT hprobes typed hlabels hLC
    hpos]

/-- **At every key of a table of the expression of the walk of the route whose moved pieces carry a rail every
stretch has at most one letter** (the hypothesis `hshortT` of `routeTypedMerged_build` at the route):
`tableShortFit_route` at the final expression of the tracking elimination, its ports moved by the address map
(`routeExpr_finalKt`, `wordNodesFit_mapAddr`), the pieces moved to the compressed program with the letters and the
rails of their stretches (`routeKeys_movedFits`, `pieceLetters_moved`, `pieceHasRail_moved`). -/
theorem routeFam_hshortT {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S)
    (Sh : SharedPositions (routeRd X)) {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H]
    (TL' : LiftedLetters RT (routeRd X).letters H) (ws : WordProgram) (ρ : H) :
    WordNodesFit TL' (routeEx X) ws
      (fun _ J o => MergedTableShort (X := routeEx X) (compactProg Sh PCW[p, S]) (routeRail X)
        (routeMovedOrigins X p hpos S) J o) ρ
      (routeExpr (decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X)
        (respellState p)).1 PHI[p, S]) 0 := by
  rw [routeExpr_finalKt X hT hprobes typed hlabels hLC hpos]
  refine wordNodesFit_mapAddr TL' (routeEx X) ws ws _ (fun J o hQ => ?_) ρ ρ _ 0
    (tableShortFit_route X hT hprobes typed hlabels hLC hpos Sh TL' (routeEx X) ws ρ)
  intro hra l s t hJ w b s' e x hm
  have hmv := routeKeys_movedFits X hT hprobes typed hlabels hLC hpos hS o
  rw [routeMovedOrigins_eq] at hra hm
  rw [List.any_map] at hra
  have hra0 : ((((FK[p, hpos]).2.2.1.lookup o).map OP[p, hpos]).getD []).any
      (pieceHasRail (compactProg Sh ((routeDeco X p).prog (respellState p))) (routeRail X)) = true := by
    exact (any_congr_mem fun q hq => (pieceHasRail_moved Sh _ _ _ (routeRail X) hmv q hq).symm).trans hra
  obtain ⟨q', hq', hmq⟩ := List.mem_map.mp hm
  rcases q' with s₀ | ⟨w', b', s'', e', x'⟩
  · simp [movePiece] at hmq
  · have hJ' : ∃ s₁ t₁, J = .table l s₁ t₁ := by
      cases J <;> simp [CExpr.mapAddr] at hJ
      exact ⟨_, _, by rw [hJ.1]⟩
    obtain ⟨s₁, t₁, rfl⟩ := hJ'
    obtain ⟨hlt, hw, he⟩ := hmv w' b' s'' e' x' hq'
    rw [← hmq, pieceLetters_moved Sh _ _ _ _ x' hlt hw he]
    exact hQ hra0 l s₁ t₁ rfl w' b' s'' e' x' hq'

end Route

end CutGraph

end SymPlGH.Record.Direct
