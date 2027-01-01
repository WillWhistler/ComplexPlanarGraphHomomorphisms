module

public import SymPlGH.Even.Direct.RouteWalk.RouteWalkDenKeys
public import SymPlGH.Util.WithoutInfoTrees

/-!
# The split merged values of the walk of an entry of the route lie along one path

See Lemmas 14.36 and 14.37, at the merged values of the walk of an entry of the route.

At a key without rails the split merged value of the walk of an entry of the route lies along one path
(`routeWalk_hpNKeys`, the premise `hpN` of `routeWalk_turns`): the split at a read cup and at a read cap is along one
path (`pathTerm_cupNorm`, `pathTerm_capNorm`), at a strip the merged value is (`routeDen_pathKinds`) and so is its split
(`stripNorm_pathTerm`). At the other keys the merged value is the compact value placed after the replay program
(`mergedOracle_railFree_compact`): off the keys it is empty (`pathTerm_buildKey_none`); at a table other than
an island strip the pieces carry no literal letter, so the segments are runs (`passReadSegs_coupon_runs`) and the
compact value is along one path (`pathTerm_buildKey`); at an identity the merged value has no letter
(`routeMerged_identity_nil`) and repeats no reference (`noDupRef_compactTurns`), so it is along one path
(`pathTerm_of_letters_nil`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)
open PlanarCounting.Statement (ExactFieldPresentation)

section Generic

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A term without letters repeating no reference lies along one path.** -/
theorem pathTerm_of_letters_nil (lo : Letter → Fin R.letters) (P : DecoProgram) {G : Type} :
    ∀ σ : DecoSel R G, NoDupRef σ → decoSelLetters lo P σ = [] → PathTerm σ
  | .lit s, _, h => by
      show s = []
      simpa [decoSelLetters] using h
  | .ref _ _ _, _, _ => trivial
  | .cat x y, hn, h => by
      simp only [decoSelLetters, List.append_eq_nil_iff] at h
      exact ⟨pathTerm_of_letters_nil lo P x hn.1 h.1, pathTerm_of_letters_nil lo P y hn.2 h.2⟩
  | .dupRef _ _ _ _, hn, _ => hn.elim

/-- **The literal letters of the raw pieces are pieces.** -/
theorem inl_mem_numberPieces : ∀ (i : ℕ) (ps : List (RawPiece R)) (a : SelWord R),
    (.inl a : RawPiece R) ∈ ps → (.inl a : KeyPiece R) ∈ numberPieces i ps
  | _, [], _, h => absurd h List.not_mem_nil
  | i, .inl s :: ps, a, h => by
      simp only [List.mem_cons, Sum.inl.injEq] at h
      rcases h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (inl_mem_numberPieces i ps a h)
  | i, .inr (w, b, s, e, true) :: ps, a, h => by
      simp only [List.mem_cons, reduceCtorEq, false_or] at h
      exact List.mem_cons_of_mem _ (inl_mem_numberPieces (i + 1) ps a h)
  | i, .inr (w, b, s, e, false) :: ps, a, h => by
      simp only [List.mem_cons, reduceCtorEq, false_or] at h
      exact List.mem_cons_of_mem _ (inl_mem_numberPieces i ps a h)

end Generic

namespace CutGraph

section Owner

variable {L : ExactFieldPresentation} {R : RecordDatum L} {X : CompressedExpansion R.signature}
  {NT : NodeTables R.signature} {Dd : ReplayDeco} {hpos : ∀ a, 0 < R.readerCount a} {transportLabel : ℕ}
  {coreOf : ℕ → Option CoreKind} {rail : Letter → Bool} {p : MacroState}

/-- **The segments of a table coupon other than a strip whose pieces carry no literal letter are runs** (Lemma 14.34):
the transport and a leaf read runs of their target letters; another table of list `1` reads literal letters, which are
its pieces. -/
theorem passReadSegs_coupon_runs (vi : ℕ) (r : SymPlGH.Record.Direct.Expr) {l s t : ℕ}
    (hst : l = transportLabel ∨ ∀ b, coreOf l ≠ some (.sl b))
    (hinl : ∀ a, (.inl a : RawPiece R) ∉
      ((passPieces X NT Dd hpos transportLabel coreOf rail p (.coupon l s t) 0).lookup
        (inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t))).getD []) :
    ∀ sg ∈ ((passReadSegs X NT Dd hpos transportLabel coreOf rail p vi r (.coupon l s t) 0).lookup
        (inWords NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t))).getD [], sg.IsRun := by
  have hls : ∀ x b d sg, sg ∈ letterSegs (R := R) rail p x b d → sg.IsRun := by
    intro x b d sg hsg
    unfold letterSegs at hsg
    split_ifs at hsg
    · exact absurd hsg List.not_mem_nil
    · rw [List.mem_singleton.mp hsg]
      trivial
  intro sg hsg
  by_cases hl1 : NT.listOne l = true
  swap
  · simp [passReadSegs, hl1] at hsg
  by_cases htl : l = transportLabel
  · subst htl
    simp [passReadSegs, hl1] at hsg
    exact hls _ _ _ sg hsg
  have hsl : ∀ b, coreOf l ≠ some (.sl b) := hst.resolve_left htl
  have hother : ∀ e,
      X.table l (portWordAt (Dd.words p) (Dd.raOf p s, false)) (portWordAt (Dd.words p) (Dd.raOf p t, false)) =
        some e → (∀ b, coreOf l ≠ some (.dl b)) → False := by
    intro e hX hdl
    refine hinl (zeroSel hpos (SymPlGH.Evaluation.Odd.Record.Expr.readLetters e)) ?_
    cases hco : coreOf l with
    | none => simp [passPieces, hl1, htl, hco, hX]
    | some k =>
        cases k with
        | cl s' ch => simp [passPieces, hl1, htl, hco, hX]
        | cu s' => simp [passPieces, hl1, htl, hco, hX]
        | dp s' => simp [passPieces, hl1, htl, hco, hX]
        | sl s' => exact absurd hco (hsl s')
        | dl s' => exact absurd hco (hdl s')
  cases hco : coreOf l with
  | none =>
      cases hX : X.table l (portWordAt (Dd.words p) (Dd.raOf p s, false))
          (portWordAt (Dd.words p) (Dd.raOf p t, false)) with
      | none => simp [passReadSegs, hl1, htl, hco, hX] at hsg
      | some e => exact (hother e hX (by simp [hco])).elim
  | some k =>
      cases k with
      | sl s' => exact absurd hco (hsl s')
      | dl s' =>
          simp only [passReadSegs, hl1, htl, hco, ↓reduceIte, Nat.zero_add, List.lookup, beq_self_eq_true,
            Option.getD_some, List.mem_flatMap, List.mem_append] at hsg
          obtain ⟨j, -, hj⟩ := hsg
          rcases hj with ((hj | hj) | hj) | hj <;> exact hls _ _ _ sg hj
      | cl s' ch =>
          cases hX : X.table l (portWordAt (Dd.words p) (Dd.raOf p s, false))
              (portWordAt (Dd.words p) (Dd.raOf p t, false)) with
          | none => simp [passReadSegs, hl1, htl, hco, hX] at hsg
          | some e => exact (hother e hX (by simp [hco])).elim
      | cu s' =>
          cases hX : X.table l (portWordAt (Dd.words p) (Dd.raOf p s, false))
              (portWordAt (Dd.words p) (Dd.raOf p t, false)) with
          | none => simp [passReadSegs, hl1, htl, hco, hX] at hsg
          | some e => exact (hother e hX (by simp [hco])).elim
      | dp s' =>
          cases hX : X.table l (portWordAt (Dd.words p) (Dd.raOf p s, false))
              (portWordAt (Dd.words p) (Dd.raOf p t, false)) with
          | none => simp [passReadSegs, hl1, htl, hco, hX] at hsg
          | some e => exact (hother e hX (by simp [hco])).elim

end Owner

end CutGraph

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
local notation "𝐓" => (routeTD X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
without_info_trees
local notation "𝐓₀" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
without_info_trees
local notation "𝐋" => routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))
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
local notation "KD" => wordKinds (routeStripL X) TLab CF
without_info_trees
local notation "LW" => liftLeaf 𝐋 code (EvenProg.outPC 𝐋 (routeEx X) (eraseDecorated PF)) CF Y
without_info_trees
local notation "LR" => liftLeaf 𝐋 code (EvenProg.outPC 𝐋 (routeEx X) ((routeDeco X p).words (respellState p))) CR Y
without_info_trees
local notation "PVW" => pairValue (routeSlotTwistR X).act (routeSlotTwistR X).mul (CRB).words LW
without_info_trees
local notation "WPW" => turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated PF)
without_info_trees
local notation "LIW" =>
  slotLiftsC 𝐋 (routeEx X) (eraseDecorated PF) WPW (EvenProg.outPC 𝐋 (routeEx X) (eraseDecorated PF)) 1 CF
without_info_trees
local notation "ORG" => fun o => ((OT).lookup o).getD []
without_info_trees
local notation "RV" => fun k => ((Tm.lookup k).getD (.lit [])).map pvO
without_info_trees
local notation "MO" k:max => normAt (compactProg CRB PZ).len ((KD).getD k 0)
  (mergedOracle (compactProg CRB PZ) PVW (routeRail X) ((CRB).turns.map fun t => (t.1, t.2.shiftRefs (PZ).length))
    ORG k)
without_info_trees
local notation "MM" k:max => mergedOracle (compactProg CRB PZ) PVW (routeRail X)
  ((CRB).turns.map fun t => (t.1, t.2.shiftRefs (PZ).length)) ORG k
without_info_trees
local notation "TAU" k:max => (((CRB).turns.lookup k).getD (.lit []))

/-- **At an identity of the compiled expression of the route the merged value of an entry has no letter**
(Lemmas 14.34 and 14.37): an identity has no turn coordinate (`routeWalk_letterFit_route`). -/
theorem routeMerged_identity_nil {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd)
    {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) (eraseDecorated PF) CF = some (E, ps)) {off : ℕ} {w : ℕ × Bool}
    (hJ : CutGraph.WordNodeAt (FK).1 off (.identity w)) :
    decoSelLetters (routeEx X).letterOf PF
      ((((routeMerged CRB PCW PHI (routeRail X) (CRB).turns OT).1).lookup off).getD (.lit [])) = [] := by
  have hJF : CutGraph.WordNodeAt CF off ((CExpr.identity w : CExpr (𝐓₀).signature).mapAddr
      fun q => (phiOf PHI q.1, q.2)) :=
    wordNodeAt_mapAddr_of _ _ off _ (by rw [finalExpr_route X hT hprobes typed hlabels hLC hpos]; exact hJ)
  have hlf := routeWalk_letterFit_route X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd (routeTL X) 1
  obtain ⟨-, -, hfit⟩ := wordNodesFit_slotLifts_at (routeTL X) (routeEx X) (eraseDecorated PF) WPW _ 1 CF 0 hlf off
    _ hJF
  obtain ⟨-, -, E', ps', hE'⟩ := wordNodesFit_slotLifts_at (routeTL X) (routeEx X) (eraseDecorated PF) WPW _ 1 CF 0
    (wordNodesFit_expands (routeTL X) (routeEx X) (eraseDecorated PF) CF 1 0 hE) off _ hJF
  rw [Nat.zero_add] at hfit
  have hwp : turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated PF)
      ((CExpr.identity w : CExpr (𝐓₀).signature).mapAddr fun q => (phiOf PHI q.1, q.2)) = [] := rfl
  have h0 := hfit E' ps' hE'
  rw [hwp] at h0
  exact List.forall₂_nil_left_iff.mp h0

set_option maxHeartbeats 390000 in
/-- **At a key without rails the split merged value of the walk of an entry of the route lies along one path**
(Lemmas 14.36 and 14.37; the premise `hpN` of `routeWalk_turns`): at a read cup and a read cap the split is along
one path, at a strip the merged value is (`routeDen_pathKinds`), and at the other keys the compact value is: empty off
the keys, runs at a table other than an island strip (`passReadSegs_coupon_runs`), without letters and repeated
references at an identity (`routeMerged_identity_nil`, `noDupRef_compactTurns`). -/
theorem routeWalk_hpNKeys {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd) {d : ℕ} (code : (𝐓).Perms ↪ Fin d)
    (Y : List (Fin d)) {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) (eraseDecorated PF) CF = some (E, ps)) :
    ∀ k, ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = false → PathTerm (MO k) := by
  intro k hrf
  by_cases h1 : (KD).getD k 0 = 1
  · rw [h1, normAt_cup]
    exact pathTerm_cupNorm _ _
  by_cases h2 : (KD).getD k 0 = 2
  · rw [h2, normAt_cap]
    exact pathTerm_capNorm _ _
  have hMk₀ := mergedOracle_railFree_compact CRB PZ PVW (routeRail X) ORG k hrf
  have hMk : (MM k) = ((TAU k).shiftRefs (PZ).length).map PVW := hMk₀
  by_cases h3 : (KD).getD k 0 = 3
  · have hpM : PathTerm (MM k) :=
      routeDen_pathKinds X hT hprobes typed hlabels hLC hpos TP ss rd PHI PVW k hrf (Or.inr (Or.inr h3))
    rw [h3, normAt_strip]
    exact stripNorm_pathTerm _ hpM
  rw [normAt_of_ne _ h1 h2 h3, hMk]
  refine CutGraph.pathTerm_map _ _ (pathTerm_shiftRefs _ _ ?_)
  cases ho : (FK).2.2.1.lookup k with
  | none =>
      exact pathTerm_buildKey_none (routeEx X) (routeTableSide X).NT TT hpos TLab CO LO TS (routeRail X)
        (respellState p) TP ss rd joinSels (CutReads.buildJoins_joinSels _) ho
  | some o =>
      obtain ⟨J, hJ⟩ := routeKey_wordNode X hpos ho
      have hJF : CutGraph.WordNodeAt CF k (J.mapAddr fun q => (phiOf PHI q.1, q.2)) :=
        wordNodeAt_mapAddr_of _ _ k _ (by rw [finalExpr_route X hT hprobes typed hlabels hLC hpos]; exact hJ)
      have hkind : (KD).getD k 0 = (wordKinds (routeStripL X) TLab J).getD 0 0 := by
        rw [getD_wordKinds_of_wordNodeAt (routeStripL X) TLab CF k _ hJF, wordKinds_mapAddr]
      rcases wordNodeAt_isNode _ _ _ hJ with ⟨l, s₀, t₀, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩
      · have e : (wordKinds (routeStripL X) TLab (.table l s₀ t₀ : CExpr (𝐓₀).signature)).getD 0 0 =
            if (routeStripL X l && l != TLab) = true then 3 else 0 := rfl
        have hst : l = TLab ∨ ∀ b', CO l ≠ some (.sl b') := by
          by_cases hl : l = TLab
          · exact Or.inl hl
          · refine Or.inr fun b' hb' => h3 ?_
            have hs : routeStripL X l = true := decide_eq_true ⟨b', hb'⟩
            rw [hkind, e]
            simp [hs, hl]
        obtain ⟨v, r, s₁, t₁, hvr, hc, hl1, rfl, rfl, ⟨k', rfl⟩, hpieces, hsegs⟩ :=
          tableKey_finalKt (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X)
            (respellState p) hJ ho
        refine pathTerm_buildKey (routeEx X) (routeTableSide X).NT TT hpos TLab CO LO TS (routeRail X)
          (respellState p) TP ss rd joinSels (fun l h => pathTerm_joinSels l h) (CutReads.buildJoins_joinSels _) ho
          fun x hx => ?_
        erw [hsegs] at hx
        refine passReadSegs_coupon_runs v r hst (fun a ha => ?_) x hx
        dsimp only at hrf
        rw [lookup_map_snd, ho, Option.map_some, Option.getD_some, hpieces] at hrf
        have hm := inl_mem_numberPieces 0 _ a ha
        have := List.any_eq_false.mp hrf _ hm
        simp [pieceHasRail] at this
      · have hnil := routeMerged_identity_nil X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd hE hJ
        have hr := railFree_moveOrigins CRB PHI (routeRail X) OT
          (routeDen_moved X hT hprobes typed hlabels hLC hpos hS k) hrf
        rw [letters_routeMerged_free (routeEx X).letterOf CRB PCW PZ PHI (routeRail X) OT (build_words_zero _) hr PVW,
          decoSelLetters_map] at hnil
        refine pathTerm_of_shiftRefs (PZ).length _ (pathTerm_of_letters_nil (routeEx X).letterOf (compactProg CRB PZ) _
          ?_ hnil)
        have hnd := noDupRef_compactTurns (cutReadsOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO
          (routeRail X) LO TS (respellState p) TP ss rd) (PZ).length k
        rw [lookup_compactTurns] at hnd
        cases hτ : (CRB).turns.lookup k with
        | none => trivial
        | some τ =>
            rw [hτ] at hnd
            exact hnd
      · exact (h1 (hkind.trans rfl)).elim
      · exact (h2 (hkind.trans rfl)).elim

end Route

end SymPlGH.Record.Direct
