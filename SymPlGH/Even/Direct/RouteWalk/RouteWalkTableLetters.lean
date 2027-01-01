module

public import SymPlGH.Even.Direct.Route.RouteMergedRailLifts
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkLetterFit
public import SymPlGH.Even.Direct.Cut.CutRunLabels
public import SymPlGH.Even.Direct.Cut.CutRunLetters
public import SymPlGH.Even.Direct.Cut.CutGraphCorrectRoute
public import SymPlGH.Even.Direct.Cut.CutPartnersClosed
public import SymPlGH.Even.Direct.PositionsFarSizes
public import SymPlGH.Even.Direct.Route.RouteEnvTables

/-!
# The letters of the merged table of an entry of the route

See Lemmas 14.36 and 14.37 (the rails put back into the values of the
keys, the letters off the rails read from the compact values).

The merged table of the turn slots, over a program followed by the standalone nodes of the positions with sharing,
reads at every key a given list of letters when the keys of the positions are the given keys, every key without a rail
keeps those letters in its compact value, and the pieces of every key with a rail, whose blocks off the rails read the
letters of their stretches, read them (`tableLetters_mergeTurnsW_of`). Moving the pieces to nodes with the same words
keeps their letters and their rails (`pieceLetters_movePiece`, `pieceHasRail_movePiece`).

At the route the table of an entry is the merged table over the compressed program with the pieces of the origins of the
tracking elimination moved by the address map. A key without a rail keeps in its compact value the letters of the value
of the instrumented elimination (`railFreeKey_compactLetters`), and the pieces of a key with a rail read them
(`railKey_piecesLetters`). So the table of an entry reads at every key the letters of the value of the elimination
(`routeMerged_letters`), the premise of the letter fit at the expression of the entry (`routeWalk_letterFit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The letters of a merged table -/

section TableLetters

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **The merged table of the turn slots reads given letters at every key** (Lemmas 14.36 and 14.37), over the
program followed by the standalone nodes of the positions with sharing: when the keys of the positions are the given
keys, off which the letters are empty, the origins sit at given keys, every key without a rail keeps the letters in its
compact value, and the pieces of every key with a rail, whose blocks off the rails read the letters of their
stretches, read the letters. -/
theorem tableLetters_mergeTurnsW_of (lo : Letter → Fin R₀.letters) (P₀ : DecoProgram) (S : SharedPositions R₀)
    (rail : Letter → Bool) (origs : List (ℕ × List (KeyPiece R₀))) (keys : List ℕ)
    (tgt : ℕ → List (Fin R₀.letters)) (hbase : S.words[0]? = some .one) (hkeysS : S.turns.map Prod.fst = keys)
    (horig : ∀ off ∈ origs.map Prod.fst, off ∈ keys) (hnil : ∀ off, off ∉ keys → tgt off = [])
    (hfree : ∀ off ∈ keys, ((origs.lookup off).getD []).any (pieceHasRail (compactProg S P₀) rail) = false →
      ∃ τ, S.turns.lookup off = some τ ∧ decoSelLetters lo S.extra τ = tgt off)
    (hrail : ∀ off ∈ keys, ((origs.lookup off).getD []).any (pieceHasRail (compactProg S P₀) rail) = true →
      piecesLetters lo (compactProg S P₀) ((origs.lookup off).getD []) = tgt off)
    (hblk : ∀ off ∈ keys, ((origs.lookup off).getD []).any (pieceHasRail (compactProg S P₀) rail) = true →
      BlocksAligned (compactProg S P₀) lo rail (((compactTurns S P₀.length).lookup off).getD (.lit []))
        ((origs.lookup off).getD [])) (off : ℕ) :
    decoSelLetters lo (compactProg S P₀) (((mergeTurnsW (compactProg S P₀) S.words rail
        (compactTurns S P₀.length) origs (mergeKeys (compactTurns S P₀.length) origs) S.words).1.lookup off).getD
        (.lit [])) = tgt off := by
  have hm := lookup_mergeTurnsW (compactProg S P₀) S.words (fun _ => (1 : Unit)) hbase rail
    (compactTurns S P₀.length) origs (extendsW_refl _) (extendsW_refl _) off
  rw [lookup_map_sel] at hm
  have hL : decoSelLetters lo (compactProg S P₀) (((mergeTurnsW (compactProg S P₀) S.words rail
      (compactTurns S P₀.length) origs (mergeKeys (compactTurns S P₀.length) origs) S.words).1.lookup off).getD
      (.lit [])) = decoSelLetters lo (compactProg S P₀) (mergedOracle (compactProg S P₀)
        (groupWordValue S.words fun _ => (1 : Unit)) rail (compactTurns S P₀.length)
        (fun o => (origs.lookup o).getD []) off) := by
    rw [← hm]
    cases (mergeTurnsW (compactProg S P₀) S.words rail (compactTurns S P₀.length) origs
      (mergeKeys (compactTurns S P₀.length) origs) S.words).1.lookup off with
    | none => rfl
    | some σ => simp [decoSelLetters_map]
  rw [hL]
  by_cases hk : off ∈ keys
  · by_cases hr : ((origs.lookup off).getD []).any (pieceHasRail (compactProg S P₀) rail) = true
    · rw [mergedOracle, decoSelLetters_mergeKey_rail _ _ lo rail _ _ hr (hblk off hk hr)]
      exact hrail off hk hr
    · obtain ⟨τ, hτ, hlet⟩ := hfree off hk (by simpa using hr)
      simp only [mergedOracle, mergeKey]
      rw [ite_eq_right hr, decoSelLetters_map, lookup_compactTurns, hτ]
      show decoSelLetters lo (compactProg S P₀) (τ.shiftRefs P₀.length) = tgt off
      rw [compactProg, decoSelLetters_append_shiftRefs]
      exact hlet
  · have hS : S.turns.lookup off = none := by
      cases h : S.turns.lookup off with
      | none => rfl
      | some _ => exact absurd (hkeysS ▸ mem_map_fst_of_lookup h) hk
    have hO : origs.lookup off = none := by
      cases h : origs.lookup off with
      | none => rfl
      | some _ => exact absurd (horig off (mem_map_fst_of_lookup h)) hk
    simp only [mergedOracle, mergeKey]
    rw [hnil off hk]
    simp [hS, hO, lookup_compactTurns, decoSelLetters, DecoSel.map]

/-- **A piece moved to a node with the same word reads the same letters.** -/
theorem pieceLetters_movePiece (lo : Letter → Fin R₀.letters) {P P' : DecoProgram} (ψ : ℕ → ℕ) (q : KeyPiece R₀)
    (h : ∀ w b s e i, q = .inr (w, b, s, e, i) → P'.word (ψ w) = P.word w) :
    pieceLetters lo P' (movePiece ψ q) = pieceLetters lo P q := by
  rcases q with s | ⟨w, b, s, e, i⟩
  · rfl
  · simp only [movePiece, pieceLetters, decoWordAt, h w b s e i rfl]

/-- **A piece moved to a node with the same word carries a rail exactly when it carries one.** -/
theorem pieceHasRail_movePiece (rail : Letter → Bool) {P P' : DecoProgram} (ψ : ℕ → ℕ) (q : KeyPiece R₀)
    (h : ∀ w b s e i, q = .inr (w, b, s, e, i) → P'.word (ψ w) = P.word w) :
    pieceHasRail P' rail (movePiece ψ q) = pieceHasRail P rail q := by
  rcases q with s | ⟨w, b, s, e, i⟩
  · rfl
  · simp only [movePiece, pieceHasRail, railIn, decoWordAt, h w b s e i rfl]

/-- **The merged table over a second program with the pieces moved reads the letters of the values of an
elimination** (Lemmas 14.36 and 14.37): the pieces of the origins fit in the first program and move to nodes of the
second with the same words; over the first program every key without a rail keeps in its compact value the letters of
the value of the elimination and the pieces of every key with a rail read them; the keys of the positions and of the
origins are those of the elimination. Then, when the blocks off the rails of the moved pieces read the letters of their
stretches, the merged table over the second program reads at every key the letters of the value of the elimination. -/
theorem routeMerged_letters_of_moved (lo : Letter → Fin R₀.letters) (P0 Pc : DecoProgram) (S : SharedPositions R₀)
    (tab : List (ℕ × ℕ)) (rail : Letter → Bool) (origs : List (ℕ × List (KeyPiece R₀))) (W : NodeW R₀)
    (hbase : S.words[0]? = some .one) (hkT : S.turns.map Prod.fst = W.2.2.1.map Prod.fst)
    (horig : origs.map Prod.fst = W.2.2.1.map Prod.fst)
    (hmv : ∀ off w b s e i, (.inr (w, b, s, e, i) : KeyPiece R₀) ∈ (origs.lookup off).getD [] →
      phiOf tab w < Pc.length ∧ Pc.word (phiOf tab w) = P0.word w)
    (hfits : ∀ off, ∀ q ∈ (origs.lookup off).getD [], PieceFits P0 q)
    (hfree : ∀ off σ, W.2.2.1.lookup off = some σ →
      ((origs.lookup off).getD []).any (pieceHasRail (compactProg S P0) rail) = false →
        decoSelLetters lo (compactProg S P0) (((compactTurns S P0.length).lookup off).getD (.lit [])) =
          decoSelLetters lo P0 σ)
    (hrail : ∀ off σ, W.2.2.1.lookup off = some σ →
      ((origs.lookup off).getD []).any (pieceHasRail (compactProg S P0) rail) = true →
        ((origs.lookup off).getD []).flatMap (pieceLetters lo (compactProg S P0)) = decoSelLetters lo P0 σ)
    (hblk : ∀ off ∈ W.2.2.1.map Prod.fst,
      (((moveOrigins tab origs).lookup off).getD []).any (pieceHasRail (compactProg S Pc) rail) = true →
      BlocksAligned (compactProg S Pc) lo rail (((compactTurns S Pc.length).lookup off).getD (.lit []))
        (((moveOrigins tab origs).lookup off).getD [])) (k : ℕ) :
    decoSelLetters lo (compactProg S Pc) ((((routeMerged S Pc tab rail S.turns origs).1).lookup k).getD (.lit [])) =
      decoSelLetters lo P0 (valueW W k) := by
  have hlook : ∀ off, ((moveOrigins tab origs).lookup off).getD [] =
      ((origs.lookup off).getD []).map (movePiece (phiOf tab)) := by
    intro off
    rw [moveOrigins, lookup_map_snd]
    cases origs.lookup off <;> rfl
  have hword : ∀ off, ∀ q ∈ (origs.lookup off).getD [], ∀ w b s e i, q = .inr (w, b, s, e, i) →
      (compactProg S Pc).word (phiOf tab w) = P0.word w := by
    intro off q hq w b s e i hqe
    subst hqe
    obtain ⟨hlt, hw⟩ := hmv off w b s e i hq
    rw [compactProg, DecoProgram.word_append _ _ hlt]
    exact hw
  have hany : ∀ off, (((origs.lookup off).getD []).map (movePiece (phiOf tab))).any
      (pieceHasRail (compactProg S Pc) rail) =
        ((origs.lookup off).getD []).any (pieceHasRail (compactProg S P0) rail) := by
    intro off
    have h : ∀ l : List (KeyPiece R₀), (∀ q ∈ l, q ∈ (origs.lookup off).getD []) →
        (l.map (movePiece (phiOf tab))).any (pieceHasRail (compactProg S Pc) rail) =
          l.any (pieceHasRail (compactProg S P0) rail) := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons q l ih =>
          intro hl
          have hq := hl q List.mem_cons_self
          simp only [List.map_cons, List.any_cons]
          rw [pieceHasRail_movePiece rail (phiOf tab) q (hword off q hq),
            pieceHasRail_compactProg S P0 rail (hfits off q hq), ih fun x hx => hl x (List.mem_cons_of_mem _ hx)]
    exact h _ fun _ hx => hx
  have hlet : ∀ off, piecesLetters lo (compactProg S Pc) (((origs.lookup off).getD []).map (movePiece (phiOf tab))) =
      ((origs.lookup off).getD []).flatMap (pieceLetters lo (compactProg S P0)) := by
    intro off
    rw [piecesLetters, List.flatMap_map]
    refine List.flatMap_congr fun q hq => ?_
    rw [pieceLetters_movePiece lo (phiOf tab) q (hword off q hq),
      pieceLetters_compactProg S P0 lo (hfits off q hq)]
  refine tableLetters_mergeTurnsW_of lo Pc S rail (moveOrigins tab origs) (W.2.2.1.map Prod.fst)
    (fun k => decoSelLetters lo P0 (valueW W k)) hbase hkT ?_ ?_ ?_ ?_ hblk k
  · intro off hoff
    rw [moveOrigins, List.map_map] at hoff
    rw [← horig]
    simpa [List.map_map, Function.comp_def] using hoff
  · intro off hoff
    have hn : W.2.2.1.lookup off = none := by
      cases h : W.2.2.1.lookup off with
      | none => rfl
      | some _ => exact absurd (mem_map_fst_of_lookup h) hoff
    simp only [valueW, hn, Option.getD_none]
    rfl
  · intro off hoff hr
    obtain ⟨σ, hσ⟩ : ∃ σ, W.2.2.1.lookup off = some σ := Option.ne_none_iff_exists'.mp (lookup_ne_none_of_mem hoff)
    obtain ⟨τ, hτ⟩ : ∃ τ, S.turns.lookup off = some τ :=
      Option.ne_none_iff_exists'.mp (lookup_ne_none_of_mem (hkT ▸ hoff))
    rw [hlook, hany] at hr
    have h := hfree off σ hσ hr
    rw [lookup_compactTurns, hτ, Option.map_some, Option.getD_some, compactProg,
      decoSelLetters_append_shiftRefs] at h
    refine ⟨τ, hτ, ?_⟩
    simp only [valueW, hσ, Option.getD_some]
    exact h
  · intro off hoff hr
    obtain ⟨σ, hσ⟩ : ∃ σ, W.2.2.1.lookup off = some σ := Option.ne_none_iff_exists'.mp (lookup_ne_none_of_mem hoff)
    rw [hlook, hany] at hr
    rw [hlook, hlet]
    simp only [valueW, hσ, Option.getD_some]
    exact hrail off σ hσ hr

end TableLetters

/-! ## The route -/

section Route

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

/-- **The table of origins of the keys of the route**: at every key of the tracking elimination of the respelled
state, the pieces of its origin. -/
abbrev routeOriginTable (p : MacroState) (hpos : ∀ a, 0 < (routeRd X).readerCount a) :
    List (ℕ × List (KeyPiece (routeRd X))) :=
  (finalKt (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (respellState p)).2.2.1.map fun t => (t.1, originPieces (routeEx X) (routeTableSide X).NT (routeDeco X p) hpos
      (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
      (respellState p) t.2)

/-- **The table of an entry of the route reads at every key the letters of the value of the instrumented elimination**
(Lemmas 14.36 and 14.37): at the respelled terminal state, under the hypotheses of `routeDeco_laws`, at a
straight-line program `S` of the keys of the recipe words, starts list `ss` and read lists `rd` of the cut graph, the
merged table of the reads of the cut graph over the compressed program, with the pieces of the origins of the tracking
elimination moved by the address map, when the blocks off the rails of the keys with a rail read the letters of their
stretches (`hblk`). The premise `hTm` of `routeWalk_letterFit`. -/
theorem routeMerged_letters {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd)
    (hblk : ∀ off ∈ (decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X)
        (respellState p)).2.2.1.map Prod.fst,
      (((moveOrigins (phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S)
          (routeRecipeDatum X p).cuts) (routeOriginTable X p hpos)).lookup off).getD []).any
        (pieceHasRail (compactProg (cutReadsOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO
          (routeRail X) LO TS (respellState p) TP ss rd).build
          (compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts)) (routeRail X)) =
        true →
      BlocksAligned (compactProg (cutReadsOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO
          (routeRail X) LO TS (respellState p) TP ss rd).build
          (compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts))
        (routeEx X).letterOf (routeRail X)
        (((compactTurns (cutReadsOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO
          (routeRail X) LO TS (respellState p) TP ss rd).build
          (compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts).length).lookup
            off).getD (.lit []))
        (((moveOrigins (phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S)
          (routeRecipeDatum X p).cuts) (routeOriginTable X p hpos)).lookup off).getD []))
    (k : ℕ) :
    decoSelLetters (routeEx X).letterOf
        (compactProg (cutReadsOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) LO TS
          (respellState p) TP ss rd).build
          (compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts))
        ((((routeMerged (cutReadsOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) LO
          TS (respellState p) TP ss rd).build
          (compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts)
          (phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S)
            (routeRecipeDatum X p).cuts) (routeRail X)
          (cutReadsOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) LO TS
            (respellState p) TP ss rd).build.turns
          (routeOriginTable X p hpos)).1).lookup k).getD (.lit [])) =
      decoSelLetters (routeEx X).letterOf ((routeDeco X p).prog (respellState p))
        (valueW (decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X)
          (respellState p)) k) := by
  have hT' := respellState_terminal TT p hT hprobes
  have hB := baseFacts_route X hT hprobes typed hlabels hLC
  have hSF := startsFacts_route X hT hprobes typed hlabels hLC
  have hpr := portsOff_route X hT'
  have hkeys := keys_fst_route X hT hprobes typed hlabels hLC hpos
  have hseg : ∀ v < (respellState p).1.2.2.length, ∀ r, (vertexAt (respellState p) v).1 = .inr r →
      ∀ a ∈ r.addresses, ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a)).length =
        ((respellState p).1.1.word a).length :=
    fun v hv r hr a ha => routeDeco_segs_length X hT hprobes typed hlabels (vertexAt_mem _ hv) hr ha
  have hkT : (cutReadsOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) LO TS
      (respellState p) TP ss rd).build.turns.map Prod.fst =
      (decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X)
        (respellState p)).2.2.1.map Prod.fst := by
    show ((cutReadsOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) LO TS
      (respellState p) TP ss rd).keys.map fun k => (k.1, joinSels (k.2.map
        (cutReadsOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) LO TS
          (respellState p) TP ss rd).segSel))).map Prod.fst = _
    rw [hkeys]
    simp only [cutReadsOf, List.map_map]
    rfl
  have hko : (routeOriginTable X p hpos).map Prod.fst =
      (decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X)
        (respellState p)).2.2.1.map Prod.fst := by
    rw [hkeys, List.map_map]
    rfl
  have hfits : ∀ off, ∀ q ∈ ((routeOriginTable X p hpos).lookup off).getD [],
      PieceFits ((routeDeco X p).prog (respellState p)) q := by
    intro off q hq
    rw [lookup_map_snd] at hq
    cases ho : ((finalKt (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X)
        (respellState p)).2.2.1.lookup off) with
    | none => rw [ho] at hq; exact absurd hq List.not_mem_nil
    | some o =>
        rw [ho] at hq
        exact originPieces_fits (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X) hpos TLab CO
          (routeChartL TT) LO TS (routeRail X) (respellState p) hB hSF.rails hpr o q hq
  have hmv := routePhiOfW_origins X hT hprobes typed hlabels hLC hS (routeOriginTable X p hpos)
    fun off w b s e y h => by
    rcases keyPieces_live (routeEx X) (routeTableSide X).NT (routeDeco X p) hpos TLab CO (routeRail X)
      (respellState p) _ off h with ⟨_, _, e', _, rfl⟩ | ⟨_, _, _, t, _, rfl⟩
    · exact Or.inl ⟨e'.1, rfl⟩
    · exact Or.inr ⟨t, rfl⟩
  have hfree := railFreeKey_compactLetters (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X) hpos TLab CO
    (routeChartL TT) LO TS (routeRail X) (respellState p) hB
    (cutGraphCorrect_route X hT hprobes typed hlabels hLC hpos) (partnersClosed_route X hT hprobes typed hlabels hLC)
    hSF.ports hSF.rails hpr hseg (routeCut_endLetter_rail X hT hprobes) hkeys TP hss hrd rfl (routeEx X).letterOf
  have hrail := railKey_piecesLetters (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X) hpos TLab CO
    (routeChartL TT) LO TS (routeRail X) (respellState p) hB
    (cutGraphCorrect_route X hT hprobes typed hlabels hLC hpos) hSF.rails hpr
    (cutReadsOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) LO TS
      (respellState p) TP ss rd).build rfl (routeEx X).letterOf
  exact routeMerged_letters_of_moved (routeEx X).letterOf ((routeDeco X p).prog (respellState p))
    (compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts)
    (cutReadsOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) LO TS
      (respellState p) TP ss rd).build
    (phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S)
      (routeRecipeDatum X p).cuts) (routeRail X) (routeOriginTable X p hpos)
    (decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) (respellState p))
    (build_words_zero _) hkT hko hmv hfits hfree hrail hblk k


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

/-- **The letter fit at the expression of an entry of the route over its merged table**
(Lemmas 14.36 and 14.37): `routeWalk_letterFit` at the table of `routeMerged_letters`, when the
blocks off the rails of the
keys with a rail read the letters of their stretches (`hblk`): the premise `hfit` of the lifts of the strip values at
the expression of the entry. -/
theorem routeWalk_letterFit_merged {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd)
    (hblk : ∀ off ∈ (decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X)
        (respellState p)).2.2.1.map Prod.fst,
      (((moveOrigins (phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S)
          (routeRecipeDatum X p).cuts) (routeOriginTable X p hpos)).lookup off).getD []).any
        (pieceHasRail (compactProg (cutReadsOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO
          (routeRail X) LO TS (respellState p) TP ss rd).build
          (compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts)) (routeRail X)) =
        true →
      BlocksAligned (compactProg (cutReadsOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO
          (routeRail X) LO TS (respellState p) TP ss rd).build
          (compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts))
        (routeEx X).letterOf (routeRail X)
        (((compactTurns (cutReadsOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO
          (routeRail X) LO TS (respellState p) TP ss rd).build
          (compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts).length).lookup
            off).getD (.lit []))
        (((moveOrigins (phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S)
          (routeRecipeDatum X p).cuts) (routeOriginTable X p hpos)).lookup off).getD []))
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (Tl : LiftedLetters RT (routeRd X).letters H)
    (ρ : H) :
    WordNodesFit Tl (routeEx X) (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]))
      (fun _ J off => NodeLetterFit (routeEx X) (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]))
        (turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])))
        (routeMerged CRB[p, hpos, TP, ss, rd] PCW[p, S]
          (phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S)
            (routeRecipeDatum X p).cuts) (routeRail X) (CRB[p, hpos, TP, ss, rd]).turns
          (routeOriginTable X p hpos)).1
        (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) J off) ρ
      (routeExpr (decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO
          (routeRail X) (respellState p)).1
        (phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S)
          (routeRecipeDatum X p).cuts)) 0 :=
  routeWalk_letterFit X hT hprobes typed hlabels hLC hpos hS _ _
    (routeMerged_letters X hT hprobes typed hlabels hLC hpos hS TP hss hrd hblk) Tl ρ

end Route

end SymPlGH.Record.Direct
