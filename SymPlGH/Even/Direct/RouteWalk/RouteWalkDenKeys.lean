module

public import SymPlGH.Even.Direct.RouteWalk.RouteWalkDenFields
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkTableLetters
public import SymPlGH.Even.Direct.DenLiftsUsed
public import SymPlGH.Util.WithoutInfoTrees

/-!
# The pieces and the lifts at the keys of the walk of an entry of the route

See Lemmas 14.36 and 14.37, at the typed datum of Lemmas 13.25 and 14.37.

Every key of the tracking elimination of the route sits at a word node of the compiled expression
(`routeKey_wordNode`). At an identity the turn coordinates read nothing, so the merged value of the entry has no letter
there (the letter fit `routeWalk_letterFit_route`), hence neither has the value of the instrumented elimination
(`routeMerged_letters`) nor the pieces of the origin (`piecesLetters_compactProg`; `routeKey_identity_letters`). At a
table other than an island strip every stretch of the origin has at most one letter (`passPieces_coupon_short`). So at
every key of a kind other than a read cup, a read cap and a strip every stretch has at most one letter
(`routeKey_short`; `routeWalk_hrunKeys`, the premise `hrun` of `routeWalk_turns`). A key with a rail is no strip (`stripPieces_railFree_route`) and no read cup or cap
(`routeDen_railKinds`), so there the merged value and the value of the replay have references of at most one letter
and use the same lifts, their slots agreeing off the rails (`routeWalk_hliftsKeys`, the premise `hliftsR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph
open PlanarCounting.Statement (ExactFieldPresentation)

section Generic

/-- **A place before the number of word nodes of an expression has a word node.** -/
theorem exists_wordNodeAt_of_lt {n : ℕ} {S : CouponSignature n} :
    ∀ (c : CExpr S) (off : ℕ), off < wordCount c → ∃ J, CutGraph.WordNodeAt c off J
  | .table l s t, off, h => ⟨.table l s t, by simp only [wordCount] at h; omega, rfl⟩
  | .identity q, off, h => ⟨.identity q, by simp only [wordCount] at h; omega, rfl⟩
  | .cup q, off, h => ⟨.cup q, by simp only [wordCount] at h; omega, rfl⟩
  | .cap q, off, h => ⟨.cap q, by simp only [wordCount] at h; omega, rfl⟩
  | .comp f g, off, h => by
      by_cases hf : off < wordCount f
      · obtain ⟨J, hJ⟩ := exists_wordNodeAt_of_lt f off hf
        exact ⟨J, Or.inl hJ⟩
      · obtain ⟨J, hJ⟩ := exists_wordNodeAt_of_lt g (off - wordCount f) (by simp only [wordCount] at h; omega)
        exact ⟨J, Or.inr ⟨by omega, hJ⟩⟩
  | .tensor f g, off, h => by
      by_cases hf : off < wordCount f
      · obtain ⟨J, hJ⟩ := exists_wordNodeAt_of_lt f off hf
        exact ⟨J, Or.inl hJ⟩
      · obtain ⟨J, hJ⟩ := exists_wordNodeAt_of_lt g (off - wordCount f) (by simp only [wordCount] at h; omega)
        exact ⟨J, Or.inr ⟨by omega, hJ⟩⟩
  | .occ _, _, h => by simp [wordCount] at h
  | .read _, _, h => by simp [wordCount] at h
  | .select _, _, h => by simp [wordCount] at h

/-- **A word node is a table, an identity, a cup or a cap.** -/
theorem wordNodeAt_isNode {n : ℕ} {S : CouponSignature n} :
    ∀ (c : CExpr S) (off : ℕ) (J : CExpr S), CutGraph.WordNodeAt c off J →
      (∃ l s t, J = .table l s t) ∨ (∃ q, J = .identity q) ∨ (∃ q, J = .cup q) ∨ (∃ q, J = .cap q)
  | .table l s t, _, _, h => Or.inl ⟨l, s, t, h.2⟩
  | .identity q, _, _, h => Or.inr (Or.inl ⟨q, h.2⟩)
  | .cup q, _, _, h => Or.inr (Or.inr (Or.inl ⟨q, h.2⟩))
  | .cap q, _, _, h => Or.inr (Or.inr (Or.inr ⟨q, h.2⟩))
  | .comp f g, off, J, h => h.elim (wordNodeAt_isNode f off J) fun h' => wordNodeAt_isNode g _ J h'.2
  | .tensor f g, off, J, h => h.elim (wordNodeAt_isNode f off J) fun h' => wordNodeAt_isNode g _ J h'.2
  | .occ _, _, _, h => h.elim
  | .read _, _, _, h => h.elim
  | .select _, _, _, h => h.elim

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **A term without letters has references of at most one letter.** -/
theorem refsOneLetter_of_letters_nil (lo : Letter → Fin R₀.letters) (P : DecoProgram) {G : Type} :
    ∀ σ : DecoSel R₀ G, decoSelLetters lo P σ = [] → RefsOneLetter P σ
  | .lit _, _ => trivial
  | .ref j _ b, h => by
      have hl : (decoWordAt P j b).length = 0 := by
        simpa [decoSelLetters] using congrArg List.length h
      show (decoWordAt P j b).length ≤ 1
      omega
  | .cat x y, h => by
      simp only [decoSelLetters, List.append_eq_nil_iff] at h
      exact ⟨refsOneLetter_of_letters_nil lo P x h.1, refsOneLetter_of_letters_nil lo P y h.2⟩
  | .dupRef _ _ _ _, _ => trivial

end Generic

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

/-- **Every key of the tracking elimination of the route sits at a word node of the compiled expression.** -/
theorem routeKey_wordNode {p : MacroState} (hpos : ∀ a, 0 < (routeRd X).readerCount a) {off : ℕ}
    {o : KeyOrigin} (ho : (FK).2.2.1.lookup off = some o) : ∃ J, CutGraph.WordNodeAt (FK).1 off J :=
  exists_wordNodeAt_of_lt _ off ((wordKeys_finalKt (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO
    (routeRail X) (respellState p)).1.1 _ (mem_of_lookup_eq ho))

/-- **At an identity of the compiled expression of the route a key reads no letter** (Lemmas 13.25 and 14.37):
the identity has no turn coordinate, so the merged value of an entry there has no letter (`routeWalk_letterFit_route`),
hence neither has the value of the instrumented elimination (`routeMerged_letters`), nor the pieces of its origin
(`piecesLetters_compactProg`). -/
theorem routeKey_identity_letters {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd)
    {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) (eraseDecorated PF) CF = some (E, ps)) {off : ℕ} {w : ℕ × Bool}
    (hJ : CutGraph.WordNodeAt (FK).1 off (.identity w)) {σ : DecoSel (𝐓₀) AccTerm}
    (hσ : (DFW).2.2.1.lookup off = some σ) :
    decoSelLetters (routeEx X).letterOf PZ σ = [] ∧
      ∀ q ∈ (ORG) off, pieceLetters (routeEx X).letterOf (compactProg CRB PZ) q = [] := by
  have hT' := respellState_terminal TT p hT hprobes
  have hB := baseFacts_route X hT hprobes typed hlabels hLC
  have hSF := startsFacts_route X hT hprobes typed hlabels hLC
  have hpr := portsOff_route X hT'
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
  have hml := routeMerged_letters X hT hprobes typed hlabels hLC hpos hS TP hss hrd
    (routeBlocksAligned X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd) off
  rw [List.forall₂_nil_left_iff.mp h0] at hml
  have hval : valueW (DFW) off = σ := by
    simp only [valueW, hσ, Option.getD_some]
  rw [hval] at hml
  refine ⟨hml.symm, fun q hq => ?_⟩
  have hpl := piecesLetters_compactProg (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X) hpos TLab CO
    (routeChartL TT) LO TS (routeRail X) (respellState p) hB (cutGraphCorrect_route X hT hprobes typed hlabels hLC hpos)
    hSF.rails hpr CRB (routeEx X).letterOf hσ
  erw [← hml] at hpl
  dsimp only at hq
  rw [lookup_map_snd] at hq
  exact List.flatMap_eq_nil_iff.mp hpl q hq

/-- **At a key of the route of a kind other than a read cup, a read cap and a strip every stretch of the pieces has at
most one letter** (Lemmas 14.36 and 14.37): the key sits at a table other than an island strip, whose stretches have
at most one letter (`tableKey_finalKt`, `passPieces_coupon_short`), or at an identity, where the pieces read no letter
(`routeKey_identity_letters`). -/
theorem routeKey_short {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd)
    {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) (eraseDecorated PF) CF = some (E, ps)) {off : ℕ}
    (hoff : off ∈ (DFW).2.2.1.map Prod.fst) (h1 : (KD).getD off 0 ≠ 1) (h2 : (KD).getD off 0 ≠ 2)
    (h3 : (KD).getD off 0 ≠ 3) :
    ∀ w b s e x, (.inr (w, b, s, e, x) : KeyPiece (routeRd X)) ∈ (ORG) off →
      (pieceLetters (routeEx X).letterOf (compactProg CRB PZ) (.inr (w, b, s, e, x))).length ≤ 1 := by
  intro w b s e' x hx
  obtain ⟨σ, hσ⟩ := mem_map_fst_iff_lookup.mp hoff
  have hoff' : off ∈ (FK).2.2.1.map Prod.fst := by
    rw [← keys_fst_route X hT hprobes typed hlabels hLC hpos]
    exact hoff
  obtain ⟨o, ho⟩ := mem_map_fst_iff_lookup.mp hoff'
  obtain ⟨J, hJ⟩ := routeKey_wordNode X hpos ho
  have hJF : CutGraph.WordNodeAt CF off (J.mapAddr fun q => (phiOf PHI q.1, q.2)) :=
    wordNodeAt_mapAddr_of _ _ off _ (by rw [finalExpr_route X hT hprobes typed hlabels hLC hpos]; exact hJ)
  have hkind : (KD).getD off 0 = (wordKinds (routeStripL X) TLab J).getD 0 0 := by
    rw [getD_wordKinds_of_wordNodeAt (routeStripL X) TLab CF off _ hJF, wordKinds_mapAddr]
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
    obtain ⟨v, r, s₁, t₁, hvr, hc, hl1, rfl, rfl, ⟨k, rfl⟩, hpieces, -⟩ :=
      tableKey_finalKt (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X)
        (respellState p) hJ ho
    dsimp only at hx
    rw [lookup_map_snd, ho, Option.map_some, Option.getD_some, hpieces] at hx
    have hlen : (pieceLetters (routeEx X).letterOf (compactProg CRB PZ) (.inr (w, b, s, e', x))).length ≤ e' - s := by
      simp only [pieceLetters, List.length_take]
      omega
    obtain ⟨f, hf⟩ := mem_numberPieces_inr 0 _ hx
    have := passPieces_coupon_short hst w b s e' f hf
    omega
  · have h := (routeKey_identity_letters X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd hE hJ hσ).2
      _ hx
    rw [h]
    exact Nat.zero_le 1
  · exact (h1 (hkind.trans rfl)).elim
  · exact (h2 (hkind.trans rfl)).elim

/-- **The stretches of the pieces of every key of the route of a kind other than a read cup, a read cap and a strip
have at most one letter** (Lemma 13.25; the premise `hrun` of `routeWalk_turns`, `routeKey_short`). -/
theorem routeWalk_hrunKeys {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd)
    {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) (eraseDecorated PF) CF = some (E, ps)) :
    ∀ off, off ∈ (DFW).2.2.1.map Prod.fst → (KD).getD off 0 ≠ 1 → (KD).getD off 0 ≠ 2 →
      (KD).getD off 0 ≠ 3 → PiecesShort (routeEx X).letterOf (compactProg CRB PZ) ((ORG) off) :=
  fun off hoff h1 h2 h3 w b s e x hq =>
    routeKey_short X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd hE hoff h1 h2 h3 w b s e x hq

/-- **A key of the route whose pieces carry a rail is a table other than an island strip, or an identity**
(Lemmas 14.36 and 14.37): it is no read cup and no read cap (`routeDen_railKinds`), and the pieces of an island strip
carry no rail (`stripPieces_railFree_route`). -/
theorem routeKey_rail_kind {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a) {S : KeySLP}
    (TP : TablePieces LO TS) (ss : List CEnd) (rd : ℕ → ℕ → List (ℕ × ℕ)) {k : ℕ}
    (hr : ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = true) :
    (KD).getD k 0 ≠ 1 ∧ (KD).getD k 0 ≠ 2 ∧ (KD).getD k 0 ≠ 3 := by
  obtain ⟨hk1, hk2⟩ := routeDen_railKinds X hT hprobes typed hlabels hLC hcaps hcups hpos TP ss rd PHI (routeStripL X)
    TLab k hr
  refine ⟨hk1, hk2, fun h3 => ?_⟩
  unfold routeExpr at h3
  rw [wordKinds_mapAddr, finalExpr_route X hT hprobes typed hlabels hLC hpos] at h3
  obtain ⟨l, s, t, hJ, hsl, hne⟩ := strip_of_wordKinds (routeStripL X) TLab _ k h3
  obtain ⟨b, hb⟩ := routeStripL_sl X l hsl
  dsimp only at hr
  cases ho : (FK).2.2.1.lookup k with
  | none =>
      rw [lookup_map_snd, ho] at hr
      exact absurd hr (by simp)
  | some o =>
      obtain ⟨v, r, s₁, t₁, hvr, hc, hl1, rfl, rfl, ⟨k', rfl⟩, hpieces, -⟩ :=
        tableKey_finalKt (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X)
          (respellState p) hJ ho
      rw [lookup_map_snd, ho, Option.map_some, Option.getD_some, hpieces,
        stripPieces_railFree_route X hT hprobes typed hlabels hLC hpos hvr hc hl1 hne hb CRB] at hr
      exact Bool.false_ne_true hr

/-- **At a key of the route whose pieces carry a rail the merged value of an entry and the value of the replay use the
same lifts** (Lemmas 13.25, 14.36 and 14.37; the premise `hliftsR` of `routeWalk_turns`): the key is a table
other than an island strip or an identity (`routeKey_rail_kind`), where the stretches have at most one letter
(`routeKey_short`), so the merged value has references of at most one letter (`refsOneLetter_mergeKey_rail`), and so
has the value of the replay (`routeReplay_runLiftsIn_table`, at an identity `routeKey_identity_letters`); their slots
agree off the rails (`routeDen_slotsOff`), so they use the same lifts (`usedLifts_eq_of_slotsOff`). -/
theorem routeWalk_hliftsKeys {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd) {d : ℕ} (code : (𝐓).Perms ↪ Fin d)
    (Y : List (Fin d)) {E : Σ u v, OExpr (routeRd X).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (routeEx X) (eraseDecorated PF) CF = some (E, ps)) (Tm : List (ℕ × DecoSel (𝐓₀) ℕ))
    (pvO : ℕ → 𝐆)
    (hTm : ∀ k, ((Tm.lookup k).getD (.lit [])).map pvO =
      (((DFW).2.2.1.lookup k).getD (.lit [])).map (AccTerm.eval (fun j => (⟨(LR j).1, (LR j).2⟩ : 𝐆)) fun _ => 1)) :
    ∀ k, ((ORG) k).any (pieceHasRail (compactProg CRB PZ) (routeRail X)) = true →
      usedLifts 𝐋 (routeEx X).letterOf (compactProg CRB PZ) (MO k) ((LIW).getD k []) =
        usedLifts 𝐋 (routeEx X).letterOf PZ ((RV) k) ((LIW).getD k []) := by
  intro k hr
  obtain ⟨hk1, hk2, hk3⟩ := routeKey_rail_kind X hT hprobes typed hlabels hLC hcaps hcups hpos TP ss rd hr
  have hne : ((ORG) k) ≠ [] := by
    intro h
    rw [h] at hr
    exact absurd hr (by simp)
  cases ho : (FK).2.2.1.lookup k with
  | none =>
      exact (hne (by simp [lookup_map_snd, ho])).elim
  | some o =>
      have hoff : k ∈ (DFW).2.2.1.map Prod.fst := by
        rw [keys_fst_route X hT hprobes typed hlabels hLC hpos]
        exact mem_map_fst_iff_lookup.mpr ⟨o, ho⟩
      obtain ⟨σ, hσ⟩ := mem_map_fst_iff_lookup.mp hoff
      have hshort := routeKey_short X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd hE hoff hk1 hk2 hk3
      obtain ⟨J, hJ⟩ := routeKey_wordNode X hpos ho
      have hJF : CutGraph.WordNodeAt CF k (J.mapAddr fun q => (phiOf PHI q.1, q.2)) :=
        wordNodeAt_mapAddr_of _ _ k _ (by rw [finalExpr_route X hT hprobes typed hlabels hLC hpos]; exact hJ)
      have hkJ : (KD).getD k 0 = (wordKinds (routeStripL X) TLab J).getD 0 0 := by
        rw [getD_wordKinds_of_wordNodeAt (routeStripL X) TLab CF k _ hJF, wordKinds_mapAddr]
      have hW : ∀ (hk0 : (KD).getD k 0 = 0),
          RunLiftsIn 𝐋 (routeEx X).letterOf (compactProg CRB PZ) (MO k) ((LIW).getD k []) := fun hk0 => by
        rw [hk0, normAt_of_ne _ (by decide : (0 : ℕ) ≠ 1) (by decide : (0 : ℕ) ≠ 2) (by decide : (0 : ℕ) ≠ 3)]
        refine runLiftsIn_of_refsOneLetter 𝐋 (routeEx X).letterOf _ _ _ ?_
        unfold mergedOracle
        exact refsOneLetter_mergeKey_rail _ _ (routeEx X).letterOf (routeRail X) _ _ hr hshort
      have hRV : (RV) k = (((DFW).2.2.1.lookup k).getD (.lit [])).map
          (AccTerm.eval (fun j => (⟨(LR j).1, (LR j).2⟩ : 𝐆)) fun _ => 1) := hTm k
      have hWR : RunLiftsIn 𝐋 (routeEx X).letterOf (compactProg CRB PZ) (MO k) ((LIW).getD k []) ∧
          RunLiftsIn 𝐋 (routeEx X).letterOf PZ ((RV) k) ((LIW).getD k []) := by
        rcases wordNodeAt_isNode _ _ _ hJ with ⟨l, s, t, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩
        · have e : (wordKinds (routeStripL X) TLab (.table l s t : CExpr (𝐓₀).signature)).getD 0 0 =
              if (routeStripL X l && l != TLab) = true then 3 else 0 := rfl
          refine ⟨hW ?_, routeReplay_runLiftsIn_table X hT hprobes typed hlabels hLC hpos code Y Tm pvO hTm hJF _⟩
          rw [hkJ, e] at hk3 ⊢
          split_ifs at hk3 ⊢
          · exact absurd rfl hk3
          · rfl
        · refine ⟨hW (hkJ.trans rfl), ?_⟩
          rw [hRV, runLiftsIn_map, hσ]
          refine runLiftsIn_of_refsOneLetter 𝐋 (routeEx X).letterOf _ _ _ ?_
          exact refsOneLetter_of_letters_nil (routeEx X).letterOf PZ σ
            (routeKey_identity_letters X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd hE hJ hσ).1
        · exact (hk1 (hkJ.trans rfl)).elim
        · exact (hk2 (hkJ.trans rfl)).elim
      have hleaf : (fun j => (⟨(LR j).1, (LR j).2⟩ : 𝐆)) = fun j => (⟨(LW j).1, (LW j).2⟩ : 𝐆) := by
        rw [routeWalk_liftLeaf X hT hprobes typed hlabels hLC hpos hS CRB 𝐋 code]
      have hrv : (RV) k = (((DFW).2.2.1.lookup k).getD (.lit [])).map
          (AccTerm.eval (fun j => (⟨(LW j).1, (LW j).2⟩ : 𝐆)) fun _ => 1) := by
        rw [hRV, hleaf]
      rw [hrv] at hWR ⊢
      exact usedLifts_eq_of_slotsOff 𝐋 (routeEx X).letterOf (routeSlotTwistR X) PVW (routeRail X)
        (routeDen_slotsOff X (routeSlotTwistR X) hT hprobes typed hlabels hLC hcaps hcups hpos TP hss hrd PHI
          (routeStripL X) TLab (fun j => (⟨(LW j).1, (LW j).2⟩ : 𝐆)) k hr) hWR.1 hWR.2

end Route

end SymPlGH.Record.Direct
