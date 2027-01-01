module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripKeys
public import SymPlGH.Even.Direct.Route.RouteEnvIn
public import SymPlGH.Even.Direct.RouteStrip.RouteStripTurnsDiag
public import SymPlGH.Even.Direct.Cut.CutRunNodeBound

/-!
# The strips of the route read one node under one member

See Lemmas 14.32, 14.36 and 14.37 (the strip reads the far word and the reversed dual word; the letter of the text
and its dual share one variable).

At an island strip of the compiled expression of the route the merged value of the key is one node of the positions with
sharing read forward and then as its dual, and both readings carry the same member: the address of the unit group word
of the term of the run, the address `0` of the unit (`routeStripKey_mergeTurnsW_zero`, `routeStripKey_mergeTurnsW_one`);
the node is a standalone node of the slice of the run, a node of the compact program
(`routeStripKey_mergeTurnsW_zero_lt`, `routeStripKey_fitW_zero_lt`, `routeStripKey_fit_zero_lt`).
So does every strip table met by the walk of the expression with its addresses moved into the compressed program
(`routeStripKey_fitW_one`), and the merged table of an entry of the route (`routeStripKey_shape_one`,
`routeStripKey_fit_one`). One member for both readings makes the slots of a letter and of its dual one slot at every
tuple (the diagonal of the strip turns).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Algorithm.Bands
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

/-- **The unit term of the runs has the address `0`**: as the term of a run, and by default when no run reads it. -/
theorem CutReads.termAddr_one {L : ExactFieldPresentation} {R : RecordDatum L} (c : CutReads R) :
    c.termAddr .one = 0 := by
  by_cases h : AccTerm.one ∈ c.runTerms
  · exact (c.termAddr_spec h).2.1 rfl
  · unfold CutReads.termAddr
    rw [List.idxOf_eq_length h]
    exact List.getD_eq_default _ _ (by rw [c.terms_spec.2.1])

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

open SymPlGH.Record.Direct.KeyRuns

set_option quotPrecheck false

local notation "RD" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
local notation "XE" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table
local notation "TT" => routeTable X (routeTyping X)
local notation "TL" => (routeTable X (routeTyping X)).transportLabel
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
local notation "LO" => (routeTableSide X).NT.listOne
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)

/-- **At every island strip of the compiled expression of the route the merged value is one node of the compact
program read forward and then as its dual under one member** (Lemmas 14.36 and 14.37): as
`routeStripKey_mergeTurnsW_zero`, the node being a standalone node of the slice of the run, placed after the compressed
program. -/
theorem routeStripKey_mergeTurnsW_zero_lt {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (RD).readerCount a) {S : KeySLP}
    (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S)
    (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (TP : TablePieces listOne tsrc) (ss : List CEnd)
    (rd : ℕ → ℕ → List (ℕ × ℕ)) (origs : List (ℕ × List (KeyPiece (RD))))
    (horig : origs = (finalKt XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X)
      (respellState p)).2.2.1.map fun t =>
        (t.1, originPieces XE (routeTableSide X).NT (routeDeco X p) hpos TL CO (routeRail X) (respellState p) t.2))
    {off l : ℕ} {s t : ℕ × Bool}
    (hs : StripAt (routeStripL X) (decoFinalW XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X)
      (respellState p)).1 off l s t) :
    ∃ n, ((mergeTurnsW (compactProg (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO
        (routeRail X) listOne tsrc (respellState p) TP ss rd).build (compactDecoW (respellState p)
          (slpChains (respellState p) S) (routeRecipeDatum X p).cuts))
        (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) listOne tsrc (respellState p)
          TP ss rd).build.words (routeRail X)
        (compactTurns (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) listOne tsrc
          (respellState p) TP ss rd).build (compactDecoW (respellState p) (slpChains (respellState p) S)
            (routeRecipeDatum X p).cuts).length)
        (origs.map fun t => (t.1, t.2.map (movePiece (phiOf (phiTableW (fun _ => routeRecipeDatum X p) (respellState p)
          (slpChains (respellState p) S) (routeRecipeDatum X p).cuts)))))
        (mergeKeys (compactTurns (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X)
          listOne tsrc (respellState p) TP ss rd).build (compactDecoW (respellState p) (slpChains (respellState p) S)
            (routeRecipeDatum X p).cuts).length)
          (origs.map fun t => (t.1, t.2.map (movePiece (phiOf (phiTableW (fun _ => routeRecipeDatum X p)
            (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts))))))
        (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) listOne tsrc (respellState p)
          TP ss rd).build.words).1.lookup off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) ∧
      n < (compactProg (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) listOne tsrc
        (respellState p) TP ss rd).build (compactDecoW (respellState p) (slpChains (respellState p) S)
          (routeRecipeDatum X p).cuts)).length ∧
      ∃ st len, ReadSeg.run st len false false .one ∈
        (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) listOne tsrc
          (respellState p) TP ss rd).segs ∧
        n = ((cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) listOne tsrc
          (respellState p) TP ss rd).runEntry (st, len)).1 +
          (compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts).length := by
  obtain ⟨v, k, r, hlook, hr, hk, hL1, htl, b, hco⟩ := stripAt_origin_route X hT hprobes typed hlabels hLC hpos hs
  set c := cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) listOne tsrc
    (respellState p) TP ss rd with hc
  set Pc := compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts with hPc
  set tab := phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S)
    (routeRecipeDatum X p).cuts with htab
  -- the compact value: one node of the slice of the run, forward and then backward
  obtain ⟨st, len, hsegs⟩ := stripAt_passReadSegs (X := XE) (hpos := hpos) (rail := routeRail X) (vi := v) (r := r)
    (routeStripL X) hL1 htl hco r 0 k s t hk
  rw [Nat.zero_add] at hsegs
  have hkeys : c.keys.lookup off = some [.run st len false false .one, .run st len true true .one] := by
    show ((finalKt XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) (respellState p)).2.2.1.map
      fun t => (t.1, originSegs XE (routeTableSide X).NT (routeDeco X p) hpos TL CO (routeRail X) (respellState p)
        t.2)).lookup off = _
    rw [lookup_map_snd, hlook]
    simp only [Option.map_some, originSegs, hr, hsegs, Option.getD_some]
  have hτ : c.build.turns.lookup off = some (.cat (.ref (c.runEntry (st, len)).1 (c.termAddr .one) true)
      (.ref (c.runEntry (st, len)).1 (c.termAddr .one) false)) := by
    rw [lookup_build_turns, hkeys]
    simp [joinSels, CutReads.segSel, runNode]
  -- the pieces: the two halves of the target of the strip, off the rails
  obtain ⟨s₀, t₀, hleaf, hpp⟩ := stripAt_passPieces (X := XE) (hpos := hpos) (rail := routeRail X)
    (routeStripL X) hL1 htl hco r 0 k s t hk
  rw [Nat.zero_add] at hpp
  have hpcs : ((origs.map fun t => (t.1, t.2.map (movePiece (phiOf tab)))).lookup off).getD [] =
      (numberPieces 0 (stripPieces (R := RD) (routeDeco X p) (respellState p) s₀ t₀)).map
        (movePiece (phiOf tab)) := by
    rw [lookup_map_snd, horig, lookup_map_snd, hlook]
    simp only [Option.map_some, originPieces, hr, hpp, Option.getD_some]
  have hpf := routePureFacts X hT hprobes typed hlabels hcaps hcups v r hr
  obtain ⟨A, Y, hY, hs₀, ht₀⟩ := hpf.strips l s₀ t₀ hleaf hL1 htl ⟨b, hco⟩
  have hadd := addresses_of_mem_leavesOf hleaf
  have hst := railIn_stripHalves (routeRail_dual X) hY (P := (routeDeco X p).prog (respellState p))
    (i := (routeDeco X p).raOf (respellState p) t₀)
    (by rw [hpf.words t₀ (hadd t₀ (by simp [Expr.addresses])), ht₀])
    (n := ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) t₀)).length)
    (m := ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) s₀)).length)
    (by rw [hpf.segs t₀ (hadd t₀ (by simp [Expr.addresses])), ht₀])
    (by rw [hpf.segs s₀ (hadd s₀ (by simp [Expr.addresses])), hs₀])
  -- the word of the target moved into the compressed program
  have hφ := routePhiOfW_origins X hT hprobes typed hlabels hLC hS (α := SelWord (RD))
    [(0, [.inr ((routeDeco X p).raOf (respellState p) t₀, true, 0, 0, none)])]
    (fun o w _ _ _ _ h => Or.inr ⟨t₀, by
      by_cases ho : o = 0
      · subst ho
        simp [List.lookup] at h
        exact h.1
      · have hb : (o == 0) = false := beq_false_of_ne ho
        simp [List.lookup, hb] at h⟩) 0 ((routeDeco X p).raOf (respellState p) t₀) true 0 0 none (by simp)
  have hword : ∀ b', decoWordAt (compactProg c.build Pc) (phiOf tab ((routeDeco X p).raOf (respellState p) t₀)) b' =
      decoWordAt ((routeDeco X p).prog (respellState p)) ((routeDeco X p).raOf (respellState p) t₀) b' := by
    intro b'
    unfold decoWordAt compactProg
    rw [DecoProgram.word_append _ _ hφ.1, hφ.2]
  have hfree : ∀ q ∈ ((origs.map fun t => (t.1, t.2.map (movePiece (phiOf tab)))).lookup off).getD [],
      pieceHasRail (compactProg c.build Pc) (routeRail X) q = false := by
    rw [hpcs]
    intro q hq
    simp only [stripPieces, numberPieces, List.map_cons, List.map_nil, movePiece, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    rcases hq with rfl | rfl
    · simp only [pieceHasRail, railIn, hword]
      exact hst.1
    · simp only [pieceHasRail, railIn, hword]
      exact hst.2
  -- the merged value
  have hmem : off ∈ mergeKeys (compactTurns c.build Pc.length)
      (origs.map fun t => (t.1, t.2.map (movePiece (phiOf tab)))) :=
    List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst)
      (mem_of_lookup _ off _ (by rw [lookup_compactTurns, hτ]; rfl)))
  obtain ⟨ws', hws'⟩ := lookup_mergeTurnsW_mem (compactProg c.build Pc) c.build.words (routeRail X)
    (compactTurns c.build Pc.length) (origs.map fun t => (t.1, t.2.map (movePiece (phiOf tab)))) _ c.build.words off
    hmem
  have h0 : guardAddr c.build.words (c.termAddr .one) = 0 := by
    rw [c.termAddr_one]
    unfold guardAddr
    split <;> rfl
  have hz : ∀ {v : DecoSel (RD) ℕ} {n x : ℕ}, v = .cat (.ref n x true) (.ref n x false) → x = 0 →
      v = .cat (.ref n 0 true) (.ref n 0 false) := by
    rintro v n x h rfl
    exact h
  refine ⟨(c.runEntry (st, len)).1 + Pc.length, hz ?_ h0, ?_, st, len, ?_, rfl⟩
  · rw [hws', Option.getD_some, mergeKeyW_of_railFree _ _ _ _ _ _ hfree, lookup_compactTurns, hτ]
    rfl
  · exact c.runEntry_add_lt_compactProg (SymPlGH.Algorithm.Bands.valueWordF_root _) (rev := false) (dual := false)
      (g := .one) hkeys List.mem_cons_self Pc
  · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, mem_of_lookup_eq hkeys, List.mem_cons_self⟩)

/-- **At every island strip of the compiled expression of the route the merged value is one node read forward and
then as its dual under one member** (Lemmas 14.36 and 14.37): the key of the strip has the origin
of a word node of an
owner with an island strip there (`stripAt_origin_route`); its segments are the run of the far word and the same run
reversed and dualized (`stripAt_passReadSegs`), one slice of the values, so its compact value refers to the node of the
slice forward and then backward; its pieces are the two halves of the target of the strip (`stripAt_passPieces`), off
the rails (`railIn_stripHalves`, the far word `Y` of old letters, moved with its word into the compressed program), so
the merged value is the compact value placed after the compressed program. Over the reads of the cut graph of any
starts list and read lists, with the table of origins of the keys of the tracking elimination. -/
theorem routeStripKey_mergeTurnsW_zero {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (RD).readerCount a) {S : KeySLP}
    (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S)
    (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (TP : TablePieces listOne tsrc) (ss : List CEnd)
    (rd : ℕ → ℕ → List (ℕ × ℕ)) (origs : List (ℕ × List (KeyPiece (RD))))
    (horig : origs = (finalKt XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X)
      (respellState p)).2.2.1.map fun t =>
        (t.1, originPieces XE (routeTableSide X).NT (routeDeco X p) hpos TL CO (routeRail X) (respellState p) t.2))
    {off l : ℕ} {s t : ℕ × Bool}
    (hs : StripAt (routeStripL X) (decoFinalW XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X)
      (respellState p)).1 off l s t) :
    ∃ n, ((mergeTurnsW (compactProg (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO
        (routeRail X) listOne tsrc (respellState p) TP ss rd).build (compactDecoW (respellState p)
          (slpChains (respellState p) S) (routeRecipeDatum X p).cuts))
        (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) listOne tsrc (respellState p)
          TP ss rd).build.words (routeRail X)
        (compactTurns (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) listOne tsrc
          (respellState p) TP ss rd).build (compactDecoW (respellState p) (slpChains (respellState p) S)
            (routeRecipeDatum X p).cuts).length)
        (origs.map fun t => (t.1, t.2.map (movePiece (phiOf (phiTableW (fun _ => routeRecipeDatum X p) (respellState p)
          (slpChains (respellState p) S) (routeRecipeDatum X p).cuts)))))
        (mergeKeys (compactTurns (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X)
          listOne tsrc (respellState p) TP ss rd).build (compactDecoW (respellState p) (slpChains (respellState p) S)
            (routeRecipeDatum X p).cuts).length)
          (origs.map fun t => (t.1, t.2.map (movePiece (phiOf (phiTableW (fun _ => routeRecipeDatum X p)
            (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts))))))
        (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) listOne tsrc (respellState p)
          TP ss rd).build.words).1.lookup off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) := by
  obtain ⟨n, h, -⟩ := routeStripKey_mergeTurnsW_zero_lt X hT hprobes typed hlabels hLC hcaps hcups hpos hS listOne tsrc
    TP ss rd origs horig hs
  exact ⟨n, h⟩


/-- **At an island strip the merged value is one node read forward and then as its dual under one member**
(`routeStripKey_mergeTurnsW_zero`). -/
theorem routeStripKey_mergeTurnsW_one {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (RD).readerCount a) {S : KeySLP}
    (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S)
    (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (TP : TablePieces listOne tsrc) (ss : List CEnd)
    (rd : ℕ → ℕ → List (ℕ × ℕ)) (origs : List (ℕ × List (KeyPiece (RD))))
    (horig : origs = (finalKt XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X)
      (respellState p)).2.2.1.map fun t =>
        (t.1, originPieces XE (routeTableSide X).NT (routeDeco X p) hpos TL CO (routeRail X) (respellState p) t.2))
    {off l : ℕ} {s t : ℕ × Bool}
    (hs : StripAt (routeStripL X) (decoFinalW XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X)
      (respellState p)).1 off l s t) :
    ∃ n x, ((mergeTurnsW (compactProg (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO
        (routeRail X) listOne tsrc (respellState p) TP ss rd).build (compactDecoW (respellState p)
          (slpChains (respellState p) S) (routeRecipeDatum X p).cuts))
        (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) listOne tsrc (respellState p)
          TP ss rd).build.words (routeRail X)
        (compactTurns (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) listOne tsrc
          (respellState p) TP ss rd).build (compactDecoW (respellState p) (slpChains (respellState p) S)
            (routeRecipeDatum X p).cuts).length)
        (origs.map fun t => (t.1, t.2.map (movePiece (phiOf (phiTableW (fun _ => routeRecipeDatum X p) (respellState p)
          (slpChains (respellState p) S) (routeRecipeDatum X p).cuts)))))
        (mergeKeys (compactTurns (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X)
          listOne tsrc (respellState p) TP ss rd).build (compactDecoW (respellState p) (slpChains (respellState p) S)
            (routeRecipeDatum X p).cuts).length)
          (origs.map fun t => (t.1, t.2.map (movePiece (phiOf (phiTableW (fun _ => routeRecipeDatum X p)
            (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts))))))
        (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) listOne tsrc (respellState p)
          TP ss rd).build.words).1.lookup off).getD (.lit []) = .cat (.ref n x true) (.ref n x false) := by
  obtain ⟨n, h⟩ := routeStripKey_mergeTurnsW_zero X hT hprobes typed hlabels hLC hcaps hcups hpos hS listOne tsrc TP ss
    rd origs horig hs
  exact ⟨n, 0, h⟩

/-- **At every strip table met by the walk of the compiled expression of the route, its addresses moved into the
compressed program, the merged value is one node of the compact program read forward and then as its dual under the
address `0` of the unit** (`routeStripKey_mergeTurnsW_zero_lt`, `stripAt_mapAddr`, `wordNodesFit_stripAt`). -/
theorem routeStripKey_fitW_zero_lt {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (RD).readerCount a) {S : KeySLP}
    (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S)
    (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (TP : TablePieces listOne tsrc) (ss : List CEnd)
    (rd : ℕ → ℕ → List (ℕ × ℕ)) (origs : List (ℕ × List (KeyPiece (RD))))
    (horig : origs = (finalKt XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X)
      (respellState p)).2.2.1.map fun t =>
        (t.1, originPieces XE (routeTableSide X).NT (routeDeco X p) hpos TL CO (routeRail X) (respellState p) t.2))
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (Tl : LiftedLetters RT (RD).letters H)
    (Xc : CompressedExpansion (RD).signature) (ws : WordProgram) (ρ : H) :
    WordNodesFit Tl Xc ws (fun _ J off => ∀ l a b, J = .table l a b → routeStripL X l = true → l ≠ TL →
      ∃ n, ((mergeTurnsW (compactProg (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO
          (routeRail X) listOne tsrc (respellState p) TP ss rd).build (compactDecoW (respellState p)
            (slpChains (respellState p) S) (routeRecipeDatum X p).cuts))
          (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) listOne tsrc (respellState p)
            TP ss rd).build.words (routeRail X)
          (compactTurns (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) listOne tsrc
            (respellState p) TP ss rd).build (compactDecoW (respellState p) (slpChains (respellState p) S)
              (routeRecipeDatum X p).cuts).length)
          (origs.map fun t => (t.1, t.2.map (movePiece (phiOf (phiTableW (fun _ => routeRecipeDatum X p)
            (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts)))))
          (mergeKeys (compactTurns (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X)
            listOne tsrc (respellState p) TP ss rd).build (compactDecoW (respellState p) (slpChains (respellState p) S)
              (routeRecipeDatum X p).cuts).length)
            (origs.map fun t => (t.1, t.2.map (movePiece (phiOf (phiTableW (fun _ => routeRecipeDatum X p)
              (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts))))))
          (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) listOne tsrc (respellState p)
            TP ss rd).build.words).1.lookup off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) ∧
        n < (compactProg (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) listOne tsrc
          (respellState p) TP ss rd).build (compactDecoW (respellState p) (slpChains (respellState p) S)
            (routeRecipeDatum X p).cuts)).length ∧
        ∃ st len, ReadSeg.run st len false false .one ∈
          (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) listOne tsrc
            (respellState p) TP ss rd).segs ∧
          n = ((cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) listOne tsrc
            (respellState p) TP ss rd).runEntry (st, len)).1 +
            (compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts).length)
      ρ ((decoFinalW XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) (respellState p)).1.mapAddr
        fun q => (phiOf (phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S)
          (routeRecipeDatum X p).cuts) q.1, q.2)) 0 := by
  refine WordNodesFit.mono (fun _ J off h l a b hJ hsl _ => ?_) ρ _ 0
    (wordNodesFit_stripAt (routeStripL X) Tl Xc ws ρ _)
  obtain ⟨s, t, hst, -, -⟩ := stripAt_mapAddr (routeStripL X) _ _ off l a b (h l a b hJ hsl)
  exact routeStripKey_mergeTurnsW_zero_lt X hT hprobes typed hlabels hLC hcaps hcups hpos hS listOne tsrc TP ss rd origs
    horig hst

/-- **At every strip table met by the walk of the compiled expression of the route, its addresses moved into the
compressed program, the merged value is one node read forward and then as its dual under the address `0` of the unit**
(`routeStripKey_mergeTurnsW_zero`, `stripAt_mapAddr`, `wordNodesFit_stripAt`), at every lift of the letters and every
word program. -/
theorem routeStripKey_fitW_zero {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (RD).readerCount a) {S : KeySLP}
    (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S)
    (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (TP : TablePieces listOne tsrc) (ss : List CEnd)
    (rd : ℕ → ℕ → List (ℕ × ℕ)) (origs : List (ℕ × List (KeyPiece (RD))))
    (horig : origs = (finalKt XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X)
      (respellState p)).2.2.1.map fun t =>
        (t.1, originPieces XE (routeTableSide X).NT (routeDeco X p) hpos TL CO (routeRail X) (respellState p) t.2))
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (Tl : LiftedLetters RT (RD).letters H)
    (Xc : CompressedExpansion (RD).signature) (ws : WordProgram) (ρ : H) :
    WordNodesFit Tl Xc ws (fun _ J off => ∀ l a b, J = .table l a b → routeStripL X l = true → l ≠ TL →
      ∃ n, ((mergeTurnsW (compactProg (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO
          (routeRail X) listOne tsrc (respellState p) TP ss rd).build (compactDecoW (respellState p)
            (slpChains (respellState p) S) (routeRecipeDatum X p).cuts))
          (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) listOne tsrc (respellState p)
            TP ss rd).build.words (routeRail X)
          (compactTurns (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) listOne tsrc
            (respellState p) TP ss rd).build (compactDecoW (respellState p) (slpChains (respellState p) S)
              (routeRecipeDatum X p).cuts).length)
          (origs.map fun t => (t.1, t.2.map (movePiece (phiOf (phiTableW (fun _ => routeRecipeDatum X p)
            (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts)))))
          (mergeKeys (compactTurns (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X)
            listOne tsrc (respellState p) TP ss rd).build (compactDecoW (respellState p) (slpChains (respellState p) S)
              (routeRecipeDatum X p).cuts).length)
            (origs.map fun t => (t.1, t.2.map (movePiece (phiOf (phiTableW (fun _ => routeRecipeDatum X p)
              (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts))))))
          (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) listOne tsrc (respellState p)
            TP ss rd).build.words).1.lookup off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false))
      ρ ((decoFinalW XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) (respellState p)).1.mapAddr
        fun q => (phiOf (phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S)
          (routeRecipeDatum X p).cuts) q.1, q.2)) 0 := by
  refine WordNodesFit.mono (fun _ J off h l a b hJ hsl htl => ?_) ρ _ 0
    (routeStripKey_fitW_zero_lt X hT hprobes typed hlabels hLC hcaps hcups hpos hS listOne tsrc TP ss rd origs horig Tl
      Xc ws ρ)
  obtain ⟨n, hn, -⟩ := h l a b hJ hsl htl
  exact ⟨n, hn⟩

/-- **At every island strip of the compiled expression of the route the merged table of the entry has one node read
forward and then as its dual under one member** (Lemmas 14.36 and 14.37;
`routeStripKey_mergeTurnsW_one`). -/
theorem routeStripKey_shape_one {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (RD).readerCount a) {S : KeySLP}
    (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S)
    (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (TP : TablePieces listOne tsrc) (ss : List CEnd)
    (rd : ℕ → ℕ → List (ℕ × ℕ)) (origs : List (ℕ × List (KeyPiece (RD))))
    (horig : origs = (finalKt XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X)
      (respellState p)).2.2.1.map fun t =>
        (t.1, originPieces XE (routeTableSide X).NT (routeDeco X p) hpos TL CO (routeRail X) (respellState p) t.2))
    {off l : ℕ} {s t : ℕ × Bool}
    (hs : StripAt (routeStripL X) (decoFinalW XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X)
      (respellState p)).1 off l s t) :
    ∃ n x, ((routeMerged (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) listOne
        tsrc (respellState p) TP ss rd).build (compactDecoW (respellState p) (slpChains (respellState p) S)
          (routeRecipeDatum X p).cuts) (phiTableW (fun _ => routeRecipeDatum X p) (respellState p)
            (slpChains (respellState p) S) (routeRecipeDatum X p).cuts) (routeRail X)
        (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) listOne tsrc (respellState p)
          TP ss rd).build.turns origs).1.lookup off).getD (.lit []) = .cat (.ref n x true) (.ref n x false) :=
  routeStripKey_mergeTurnsW_one X hT hprobes typed hlabels hLC hcaps hcups hpos hS listOne tsrc TP ss rd origs horig hs

/-- **At every strip table met by the walk of the expression of the entry of the route, other than the transports, the
merged table of the entry has one node of the compact program read forward and then as its dual under the address `0`
of the unit** (`routeStripKey_fitW_zero_lt`). -/
theorem routeStripKey_fit_zero_lt {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (RD).readerCount a) {S : KeySLP}
    (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S)
    (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (TP : TablePieces listOne tsrc) (ss : List CEnd)
    (rd : ℕ → ℕ → List (ℕ × ℕ)) (origs : List (ℕ × List (KeyPiece (RD))))
    (horig : origs = (finalKt XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X)
      (respellState p)).2.2.1.map fun t =>
        (t.1, originPieces XE (routeTableSide X).NT (routeDeco X p) hpos TL CO (routeRail X) (respellState p) t.2))
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (Tl : LiftedLetters RT (RD).letters H)
    (Xc : CompressedExpansion (RD).signature) (ws : WordProgram) (ρ : H) :
    WordNodesFit Tl Xc ws (fun _ J off => ∀ l a b, J = .table l a b → routeStripL X l = true → l ≠ TL →
      ∃ n, ((routeMerged (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) listOne
          tsrc (respellState p) TP ss rd).build (compactDecoW (respellState p) (slpChains (respellState p) S)
            (routeRecipeDatum X p).cuts) (phiTableW (fun _ => routeRecipeDatum X p) (respellState p)
              (slpChains (respellState p) S) (routeRecipeDatum X p).cuts) (routeRail X)
          (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) listOne tsrc
            (respellState p) TP ss rd).build.turns origs).1.lookup off).getD (.lit []) =
        .cat (.ref n 0 true) (.ref n 0 false) ∧
        n < (compactProg (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) listOne tsrc
          (respellState p) TP ss rd).build (compactDecoW (respellState p) (slpChains (respellState p) S)
            (routeRecipeDatum X p).cuts)).length ∧
        ∃ st len, ReadSeg.run st len false false .one ∈
          (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) listOne tsrc
            (respellState p) TP ss rd).segs ∧
          n = ((cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) listOne tsrc
            (respellState p) TP ss rd).runEntry (st, len)).1 +
            (compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts).length)
      ρ (routeExpr (decoFinalW XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) (respellState p)).1
        (phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S)
          (routeRecipeDatum X p).cuts)) 0 :=
  routeStripKey_fitW_zero_lt X hT hprobes typed hlabels hLC hcaps hcups hpos hS listOne tsrc TP ss rd origs horig Tl Xc
    ws ρ

/-- **At every strip table met by the walk of the expression of the entry of the route, other than the transports, the
merged table of the entry has one node read forward and then as its dual under the address `0` of the unit**
(`routeStripKey_fitW_zero`). -/
theorem routeStripKey_fit_zero {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (RD).readerCount a) {S : KeySLP}
    (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S)
    (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (TP : TablePieces listOne tsrc) (ss : List CEnd)
    (rd : ℕ → ℕ → List (ℕ × ℕ)) (origs : List (ℕ × List (KeyPiece (RD))))
    (horig : origs = (finalKt XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X)
      (respellState p)).2.2.1.map fun t =>
        (t.1, originPieces XE (routeTableSide X).NT (routeDeco X p) hpos TL CO (routeRail X) (respellState p) t.2))
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (Tl : LiftedLetters RT (RD).letters H)
    (Xc : CompressedExpansion (RD).signature) (ws : WordProgram) (ρ : H) :
    WordNodesFit Tl Xc ws (fun _ J off => ∀ l a b, J = .table l a b → routeStripL X l = true → l ≠ TL →
      ∃ n, ((routeMerged (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) listOne
          tsrc (respellState p) TP ss rd).build (compactDecoW (respellState p) (slpChains (respellState p) S)
            (routeRecipeDatum X p).cuts) (phiTableW (fun _ => routeRecipeDatum X p) (respellState p)
              (slpChains (respellState p) S) (routeRecipeDatum X p).cuts) (routeRail X)
          (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) listOne tsrc
            (respellState p) TP ss rd).build.turns origs).1.lookup off).getD (.lit []) =
        .cat (.ref n 0 true) (.ref n 0 false))
      ρ (routeExpr (decoFinalW XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) (respellState p)).1
        (phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S)
          (routeRecipeDatum X p).cuts)) 0 :=
  routeStripKey_fitW_zero X hT hprobes typed hlabels hLC hcaps hcups hpos hS listOne tsrc TP ss rd origs horig Tl Xc
    ws ρ

/-- **At every strip table met by the walk of the expression of the entry of the route, other than the transports, the
merged table of the entry has one node read forward and then as its dual under one member**
(`routeStripKey_fitW_one`): the expression of the entry is the compiled expression of the decorated replay with its
addresses moved through the address map of the compressed program (`routeExpr`). -/
theorem routeStripKey_fit_one {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (RD).readerCount a) {S : KeySLP}
    (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S)
    (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (TP : TablePieces listOne tsrc) (ss : List CEnd)
    (rd : ℕ → ℕ → List (ℕ × ℕ)) (origs : List (ℕ × List (KeyPiece (RD))))
    (horig : origs = (finalKt XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X)
      (respellState p)).2.2.1.map fun t =>
        (t.1, originPieces XE (routeTableSide X).NT (routeDeco X p) hpos TL CO (routeRail X) (respellState p) t.2))
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (Tl : LiftedLetters RT (RD).letters H)
    (Xc : CompressedExpansion (RD).signature) (ws : WordProgram) (ρ : H) :
    WordNodesFit Tl Xc ws (fun _ J off => ∀ l a b, J = .table l a b → routeStripL X l = true → l ≠ TL →
      ∃ n x, ((routeMerged (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) listOne
          tsrc (respellState p) TP ss rd).build (compactDecoW (respellState p) (slpChains (respellState p) S)
            (routeRecipeDatum X p).cuts) (phiTableW (fun _ => routeRecipeDatum X p) (respellState p)
              (slpChains (respellState p) S) (routeRecipeDatum X p).cuts) (routeRail X)
          (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) listOne tsrc
            (respellState p) TP ss rd).build.turns origs).1.lookup off).getD (.lit []) =
        .cat (.ref n x true) (.ref n x false))
      ρ (routeExpr (decoFinalW XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) (respellState p)).1
        (phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S)
          (routeRecipeDatum X p).cuts)) 0 :=
  WordNodesFit.mono (fun _ _ _ h l a b hJ hsl hne => (h l a b hJ hsl hne).elim fun n hn => ⟨n, 0, hn⟩) ρ _ 0
    (routeStripKey_fit_zero X hT hprobes typed hlabels hLC hcaps hcups hpos hS listOne tsrc TP ss rd origs horig Tl Xc
      ws ρ)

/-- **The oracle of the walk of an entry of the route satisfies the strip condition at every word
node** (Lemmas 14.32 and 14.37, the diagonal rule, Lemma 14.36): over the merged table of the entry
split by the kinds of the word nodes of the
expression of the entry, typed at the lifts of the turn coordinates and read in a reading whose dual letters keep the
sorts and the starts of their letters, every strip table reads one typed node forward and then as its genuine dual under
one member, the two readings filling the target around the source, when the lifts of the turn coordinates of every strip
run from its right lift along the letters of its value and these letters fill the target around the
source (`hpre`). The condition `Qw` of the oracle fit of the walk for the diagonal of the strip
turns (`stripTurnsDiag_of_fits`). -/
theorem routeStrips_stripPairW {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (RD).readerCount a) {S : KeySLP}
    (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S)
    (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (TP : TablePieces listOne tsrc) (ss : List CEnd)
    (rd : ℕ → ℕ → List (ℕ × ℕ)) (origs : List (ℕ × List (KeyPiece (RD))))
    (horig : origs = (finalKt XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X)
      (respellState p)).2.2.1.map fun t =>
        (t.1, originPieces XE (routeTableSide X).NT (routeDeco X p) hpos TL CO (routeRail X) (respellState p) t.2))
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] [Fintype H] (Tl : LiftedLetters RT (RD).letters H)
    (Xc : CompressedExpansion (RD).signature) (hreaders : ∀ l a, RT.readerCount (Tl.lo l a) = (RD).readerCount a)
    (P : DecoProgram) (hmate : ∀ x, Tl.σ (Xc.letterOf (dualLetter x)) = (Tl.σ (Xc.letterOf x))⁻¹)
    (tl : Letter → H → Letter) (hdual : ∀ x l, tl (dualLetter x) (Tl.σ (Xc.letterOf x) * l) = dualLetter (tl x l))
    {D : DecoReading RT} (hD : DualStarts D) (ws : WordProgram) (wp : CExpr (RD).signature → List ℕ)
    (val : ℕ → RT.Perms)
    (hpre : WordNodesFit Tl Xc ws (fun ρ J off => ∀ l a b, J = .table l a b → routeStripL X l = true →
      ((slotLiftsC Tl Xc ws wp (EvenProg.outPC Tl Xc ws) 1 (routeExpr (decoFinalW XE (routeTableSide X).NT TT
          (routeDeco X p) hpos TL CO (routeRail X) (respellState p)).1 (phiTableW (fun _ => routeRecipeDatum X p)
            (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts))).getD off []).take
          (decoSelLetters Xc.letterOf P (((routeMerged (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL
            CO (routeRail X) listOne tsrc (respellState p) TP ss rd).build (compactDecoW (respellState p)
              (slpChains (respellState p) S) (routeRecipeDatum X p).cuts) (phiTableW (fun _ => routeRecipeDatum X p)
                (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts) (routeRail X)
            (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) listOne tsrc
              (respellState p) TP ss rd).build.turns origs).1.lookup off).getD (.lit []))).length =
        runLifts ρ ((decoSelLetters Xc.letterOf P (((routeMerged (cutReadsOf XE (routeTableSide X).NT TT
          (routeDeco X p) hpos TL CO (routeRail X) listOne tsrc (respellState p) TP ss rd).build
            (compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts)
            (phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S)
              (routeRecipeDatum X p).cuts) (routeRail X)
            (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) listOne tsrc
              (respellState p) TP ss rd).build.turns origs).1.lookup off).getD (.lit []))).map Tl.σ) ∧
      (decoSelLetters Xc.letterOf P (((routeMerged (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL
          CO (routeRail X) listOne tsrc (respellState p) TP ss rd).build (compactDecoW (respellState p)
            (slpChains (respellState p) S) (routeRecipeDatum X p).cuts) (phiTableW (fun _ => routeRecipeDatum X p)
              (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts) (routeRail X)
          (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) listOne tsrc
            (respellState p) TP ss rd).build.turns origs).1.lookup off).getD (.lit []))).length +
          (portWordAt ws a).length = (portWordAt ws b).length)
      1 (routeExpr (decoFinalW XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) (respellState p)).1
        (phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S)
          (routeRecipeDatum X p).cuts)) 0) :
    WordNodesFit Tl Xc ws (fun _ J off => StripPairW ws (routeStripL X) J
      (DecoSel.den (typedDecoProgram Tl Xc.letterOf tl P) D
        (tdOracleL Tl Xc.letterOf hreaders P (tableOracle (normTurns P.len (wordKinds (routeStripL X) TL
          (routeExpr (decoFinalW XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X)
            (respellState p)).1 (phiTableW (fun _ => routeRecipeDatum X p) (respellState p)
              (slpChains (respellState p) S) (routeRecipeDatum X p).cuts)))
          (routeMerged (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) listOne
            tsrc (respellState p) TP ss rd).build (compactDecoW (respellState p) (slpChains (respellState p) S)
              (routeRecipeDatum X p).cuts) (phiTableW (fun _ => routeRecipeDatum X p) (respellState p)
                (slpChains (respellState p) S) (routeRecipeDatum X p).cuts) (routeRail X)
            (cutReadsOf XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) listOne tsrc
              (respellState p) TP ss rd).build.turns origs).1) val)
          (slotLiftsC Tl Xc ws wp (EvenProg.outPC Tl Xc ws) 1 (routeExpr (decoFinalW XE (routeTableSide X).NT TT
            (routeDeco X p) hpos TL CO (routeRail X) (respellState p)).1 (phiTableW (fun _ => routeRecipeDatum X p)
              (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts))) off)))
      1 (routeExpr (decoFinalW XE (routeTableSide X).NT TT (routeDeco X p) hpos TL CO (routeRail X) (respellState p)).1
        (phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S)
          (routeRecipeDatum X p).cuts)) 0 :=
  wordNodesFit_stripPairW Tl Xc hreaders P (routeStripL X) TL (fun _ h => routeStripL_ne_transportLabel X h) hmate tl
    hdual hD ws wp _ val _
    (WordNodesFit.mono (fun _ _ _ h l a b hJ hsl => h l a b hJ hsl (routeStripL_ne_transportLabel X hsl)) 1 _ 0
      (routeStripKey_fit_one X hT hprobes typed hlabels hLC hcaps hcups hpos hS listOne tsrc TP ss rd origs horig Tl
        Xc ws 1)) hpre

end Route

end CutGraph

end SymPlGH.Record.Direct
