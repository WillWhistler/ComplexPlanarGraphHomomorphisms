module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripKeys
public import SymPlGH.Even.Direct.Route.RouteBlocksAligned
public import SymPlGH.Even.Direct.RouteStrip.RouteStripOracleKey
public import SymPlGH.Even.Direct.RouteStrip.RouteStripChildLift

/-!
# The node of an island strip of the route reads the far word

See Lemma 14.37 (the strip
reads the far word and the reversed dual word).

At an island strip of a compiled owner recipe the ports of the table are the source and the target of the coupon of the
recipe, and the pieces of the key are the two halves of the target (`stripAt_passPieces_ports`). The target of an
island strip is `Y · [Aᵛ, Aᵛ, A] · Yᵛ`, so its first half reads the far word `Y` and its last half has the length of
`Y`. At the route the merged table reads at every key the letters of the value of the elimination, and these are the
letters of the pieces; when the merged value at an island strip is one node read forward and then as its dual, the two
readings have one length, so the node reads the far word `Y` of the target port of the strip
(`routeStrip_farWord`). This holds at every strip table met by the walk of the expression of the entry
(`routeStripKey_fit_farWord`) and at every word subdivision reached in the walk of a core (`coreReached_tableFit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Algorithm.Bands
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

section Owner

variable {L : ExactFieldPresentation} {R : RecordDatum L} {X : CompressedExpansion R.signature}
  {NT : NodeTables R.signature} {Dd : ReplayDeco} {hpos : ∀ a, 0 < R.readerCount a} {transportLabel : ℕ}
  {coreOf : ℕ → Option CoreKind} {rail : Letter → Bool} {p : MacroState}

/-- **At an island strip of a compiled owner recipe the ports are those of a coupon of the recipe and the pieces are
the two halves of its target**: the source port is the source of the coupon, the target port its target, the first
half of the target forward and the last half of its dual reading, when the strip is a strip shape of list `1` other
than the transport. -/
theorem stripAt_passPieces_ports (isStrip : ℕ → Bool) {l : ℕ} (hL : NT.listOne l = true)
    (ht : l ≠ transportLabel) {b : Bool} (hc : coreOf l = some (.sl b)) :
    ∀ (r' : Recipe) (offW off : ℕ) (s t : ℕ × Bool),
      StripAt isStrip (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) r') off l s t →
        ∃ s₀ t₀, Expr.coupon l s₀ t₀ ∈ leavesOf r' ∧ s = (Dd.raOf p s₀, false) ∧ t = (Dd.raOf p t₀, false) ∧
          (passPieces X NT Dd hpos transportLabel coreOf rail p r' offW).lookup (offW + off) =
            some (stripPieces (R := R) Dd p s₀ t₀)
  | .coupon l0 s0 t0, offW, off, s, t, hs => by
      cases hL0 : NT.listOne l0
      · exact absurd hs (not_stripAt_of_tableFree isStrip _ (tableFree_couponExpr_of_not NT (Dd.words p) hL0)
          off l s t)
      · obtain ⟨hle, hst⟩ := stripAt_couponExpr_listOne isStrip hL0 (show StripAt isStrip
          (couponExpr NT (Dd.words p) l0 (Dd.raOf p s0) (Dd.raOf p t0)) off l s t from hs)
        obtain ⟨hoff, hll, hss, htt, -⟩ := hst
        have hoff' : off = inWords NT (Dd.words p) l0 (Dd.raOf p s0) (Dd.raOf p t0) := by omega
        subst hoff' hll
        refine ⟨s0, t0, by simp [leavesOf], hss.symm, htt.symm, ?_⟩
        simp only [passPieces, hL0, ↓reduceIte, ht, hc, List.lookup, beq_self_eq_true]
        rfl
  | .identity _, _, _, _, _, hs => hs.elim
  | .cup _, _, _, _, _, hs => hs.elim
  | .cap _, _, off, s, t, hs =>
      absurd hs (not_stripAt_of_tableFree isStrip _ (tableFree_cutCap _ _ _) off l s t)
  | .comp f g, offW, off, s, t, hs => by
      rcases hs with hs | ⟨hle, hs⟩
      · obtain ⟨s₀, t₀, hm, hs', ht', h⟩ := stripAt_passPieces_ports isStrip hL ht hc f offW off s t hs
        exact ⟨s₀, t₀, by simp [leavesOf, hm], hs', ht',
          by simp only [passPieces, List.lookup_append, h, Option.some_or]⟩
      · have hle' : wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f) ≤ off := hle
        obtain ⟨s₀, t₀, hm, hs', ht', h⟩ := stripAt_passPieces_ports isStrip hL ht hc g
          (offW + wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f))
          (off - wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f)) s t hs
        rw [show offW + wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f) +
            (off - wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f)) = offW + off by omega] at h
        have hnone : (passPieces X NT Dd hpos transportLabel coreOf rail p f offW).lookup (offW + off) = none :=
          lookup_none_of_keys (fun e he => (passPieces_keys f offW e he).2) (by omega)
        exact ⟨s₀, t₀, by simp [leavesOf, hm], hs', ht',
          by simp only [passPieces, List.lookup_append, hnone, h, Option.none_or]⟩
  | .tensor f g, offW, off, s, t, hs => by
      rcases hs with hs | ⟨hle, hs⟩
      · obtain ⟨s₀, t₀, hm, hs', ht', h⟩ := stripAt_passPieces_ports isStrip hL ht hc f offW off s t hs
        exact ⟨s₀, t₀, by simp [leavesOf, hm], hs', ht',
          by simp only [passPieces, List.lookup_append, h, Option.some_or]⟩
      · have hle' : wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f) ≤ off := hle
        obtain ⟨s₀, t₀, hm, hs', ht', h⟩ := stripAt_passPieces_ports isStrip hL ht hc g
          (offW + wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f))
          (off - wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f)) s t hs
        rw [show offW + wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f) +
            (off - wordCount (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) f)) = offW + off by omega] at h
        have hnone : (passPieces X NT Dd hpos transportLabel coreOf rail p f offW).lookup (offW + off) = none :=
          lookup_none_of_keys (fun e he => (passPieces_keys f offW e he).2) (by omega)
        exact ⟨s₀, t₀, by simp [leavesOf, hm], hs', ht',
          by simp only [passPieces, List.lookup_append, hnone, h, Option.none_or]⟩

end Owner

/-! ## The letters of the halves of a strip -/

section Halves

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The two halves of a strip target read the far word and then a word of its length** (Lemma 14.37): over a target
`Y · [Aᵛ, Aᵛ, A] · Yᵛ` of `n` segments with a source of `m` segments, the first `(n - m) / 2` letters read `Y`, and the
last `(n - m) / 2` letters of the dual reading are as many as the letters of `Y`. -/
theorem stripHalves_letters (lo : Letter → Fin R.letters) {P : DecoProgram} {i A : ℕ} {Y : Word}
    (hW : (decoWordAt P i true).map Prod.fst = Y ++ (enlargedLegWord A ++ WordNode.dualWord Y)) {n m : ℕ}
    (hn : n = (Y ++ (enlargedLegWord A ++ WordNode.dualWord Y)).length) (hm : m = (enlargedLegWord A).length) :
    (((((decoWordAt P i true).map Prod.fst).map lo).drop 0).take ((n - m) / 2 - 0) = Y.map lo) ∧
      (((((decoWordAt P i false).map Prod.fst).map lo).drop (n - (n - m) / 2)).take
        (n - (n - (n - m) / 2))).length = Y.length := by
  have hk : (n - m) / 2 = Y.length := by
    subst hn hm
    simp only [List.length_append, length_dualWord]
    omega
  have hlen : P.len i = n := by
    rw [← length_decoWordAt P i true, hn, ← hW, List.length_map]
  rw [Nat.sub_zero, hk]
  refine ⟨?_, ?_⟩
  · rw [List.drop_zero, hW, List.map_append]
    exact List.take_left' (by simp)
  · have hY : Y.length ≤ n := by
      rw [hn]
      simp only [List.length_append]
      omega
    simp only [List.length_take, List.length_drop, List.length_map, length_decoWordAt, hlen]
    omega

end Halves

/-! ## At the route -/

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

/-- **The node of the merged value of an island strip of the compiled expression of the route reads the far word of
the target port** (Lemma 14.37): when the merged value at the key of the strip is one node read
forward and then as its dual, and the target port of the strip, its address moved into the compressed program, is
`Y · [Aᵛ, Aᵛ, A] · Yᵛ` over the program of the merged table, the node reads `Y`. The merged table reads the letters of
the value of the elimination (`routeMerged_letters`), which are those of the pieces of the key
(`stripAt_passPieces_ports`, `piecesLetters_compactProg`): the far word of the target of the coupon
and a word of its length. -/
theorem routeStrip_farWord {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd)
    {off l : ℕ} {s t : ℕ × Bool}
    (hs : StripAt (routeStripL X) (decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO
      (routeRail X) (respellState p)).1 off l s t) {n : ℕ}
    (hlk : ((((routeMerged CRB[p, hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X) (CRB[p, hpos, TP, ss, rd]).turns
      (routeOriginTable X p hpos)).1).lookup off).getD (.lit [])) = .cat (.ref n 0 true) (.ref n 0 false))
    {A : ℕ} {Y : Word}
    (hb : portWordAt (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])) (phiOf PHI[p, S] t.1, t.2) =
      Y ++ (enlargedLegWord A ++ WordNode.dualWord Y)) :
    (((compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]).word n).map Prod.fst).map (routeEx X).letterOf =
      Y.map (routeEx X).letterOf := by
  obtain ⟨v, k, r, hlook, hr, hk, hL1, htl, b, hco⟩ := stripAt_origin_route X hT hprobes typed hlabels hLC hpos hs
  obtain ⟨s₀, t₀, hleaf, -, rfl, hpp⟩ := stripAt_passPieces_ports (X := routeEx X) (hpos := hpos)
    (rail := routeRail X) (routeStripL X) hL1 htl hco r 0 k s t hk
  rw [Nat.zero_add] at hpp
  have hpf := routePureFacts X hT hprobes typed hlabels hcaps hcups v r hr
  obtain ⟨A₀, Y₀, -, hs₀, ht₀⟩ := hpf.strips l s₀ t₀ hleaf hL1 htl ⟨b, hco⟩
  have hadd := addresses_of_mem_leavesOf hleaf
  have hwt := hpf.words t₀ (hadd t₀ (by simp [Expr.addresses]))
  rw [ht₀] at hwt
  -- the far word of the target port
  have hφ := routePhiOfW_origins X hT hprobes typed hlabels hLC hS (α := SelWord (routeRd X))
    [(0, [.inr ((routeDeco X p).raOf (respellState p) t₀, true, 0, 0, none)])]
    (fun o w _ _ _ _ h => Or.inr ⟨t₀, by
      by_cases ho : o = 0
      · subst ho
        simp [List.lookup] at h
        exact h.1
      · have hb : (o == 0) = false := beq_false_of_ne ho
        simp [List.lookup, hb] at h⟩) 0 ((routeDeco X p).raOf (respellState p) t₀) true 0 0 none (by simp)
  have hword : decoWordAt (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])
      (phiOf PHI[p, S] ((routeDeco X p).raOf (respellState p) t₀)) true =
      decoWordAt ((routeDeco X p).prog (respellState p)) ((routeDeco X p).raOf (respellState p) t₀) true := by
    unfold decoWordAt compactProg
    rw [DecoProgram.word_append _ _ hφ.1, hφ.2]
  dsimp only at hb
  rw [portWordAt_eraseDecorated, Bool.not_false, hword, hwt] at hb
  have hYl : Y₀.length = Y.length := by
    have h := congrArg List.length hb
    simp only [List.length_append, length_dualWord, enlargedLegWord, List.length_cons, List.length_nil] at h
    omega
  have hYY : Y = Y₀ := ((List.append_inj hb hYl).1).symm
  subst hYY
  -- the letters of the merged value are those of the pieces
  have hkeys := keys_fst_route X hT hprobes typed hlabels hLC hpos
  obtain ⟨σ, hσ⟩ := exists_lookup_of_keys _ _ hkeys off _ hlook
  have hML := routeMerged_letters X hT hprobes typed hlabels hLC hpos hS TP hss hrd
    (routeBlocksAligned X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd) off
  rw [hlk] at hML
  simp only [valueW, hσ, Option.getD_some, decoSelLetters] at hML
  have hB := baseFacts_route X hT hprobes typed hlabels hLC
  have hSF := startsFacts_route X hT hprobes typed hlabels hLC
  have hpr := portsOff_route X (respellState_terminal TT p hT hprobes)
  have hfits : ∀ q ∈ originPieces (routeEx X) (routeTableSide X).NT (routeDeco X p) hpos TLab CO (routeRail X)
      (respellState p) (KeyOrigin.word v k), PieceFits ((routeDeco X p).prog (respellState p)) q :=
    originPieces_fits (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X) hpos TLab CO (routeChartL TT) LO TS
      (routeRail X) (respellState p) hB hSF.rails hpr (KeyOrigin.word v k)
  have hpcs0 : ((((finalKt (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X)
      (respellState p)).2.2.1.lookup off).map (originPieces (routeEx X) (routeTableSide X).NT (routeDeco X p) hpos
        TLab CO (routeRail X) (respellState p))).getD []).flatMap
      (pieceLetters (routeEx X).letterOf (compactProg CRB[p, hpos, TP, ss, rd] ((routeDeco X p).prog (respellState p))))
      = decoSelLetters (routeEx X).letterOf ((routeDeco X p).prog (respellState p)) σ :=
    piecesLetters_compactProg (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X) hpos TLab CO
      (routeChartL TT) LO TS (routeRail X) (respellState p) hB
      (cutGraphCorrect_route X hT hprobes typed hlabels hLC hpos) hSF.rails hpr CRB[p, hpos, TP, ss, rd]
      (routeEx X).letterOf hσ
  rw [hlook, Option.map_some, Option.getD_some, List.flatMap_congr fun q hq =>
    pieceLetters_compactProg CRB[p, hpos, TP, ss, rd] _ (routeEx X).letterOf (hfits q hq)] at hpcs0
  have hpcs := hpcs0
  simp only [originPieces, hr, hpp, Option.getD_some] at hpcs
  simp only [stripPieces, numberPieces, List.flatMap_cons, List.flatMap_nil, List.append_nil, pieceLetters] at hpcs
  have hlt := hpf.segs t₀ (hadd t₀ (by simp [Expr.addresses]))
  have hls := hpf.segs s₀ (hadd s₀ (by simp [Expr.addresses]))
  rw [ht₀] at hlt
  rw [hs₀] at hls
  obtain ⟨h1, h2⟩ := stripHalves_letters (routeEx X).letterOf hwt hlt hls
  rw [h1] at hpcs
  -- one node read forward and then as its dual
  have he := hML.trans hpcs.symm
  have hlen : (((decoWordAt (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) n true).map Prod.fst).map
      (routeEx X).letterOf).length = (Y.map (routeEx X).letterOf).length := by
    have h := congrArg List.length he
    rw [List.length_append, List.length_append, h2] at h
    simp only [List.length_map, length_decoWordAt] at h ⊢
    omega
  simpa only [decoWordAt, ite_true] using (List.append_inj he hlen).1

/-- **At every strip table met by the walk of the expression of the entry of the route, other than the transports,
the node of a merged value read forward and then as its dual reads the far word of the target port**
(Lemma 14.37): `routeStrip_farWord` at the strips of the compiled expression (`wordNodesFit_stripAt`,
`stripAt_mapAddr`), at every lift of the letters and every word program of the walk. -/
theorem routeStripKey_fit_farWord {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd)
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (Tl : LiftedLetters RT (routeRd X).letters H)
    (Xc : CompressedExpansion (routeRd X).signature) (ws : WordProgram) (ρ : H) :
    WordNodesFit Tl Xc ws (fun _ J off => ∀ l a b, J = .table l a b → routeStripL X l = true → ∀ n,
      ((((routeMerged CRB[p, hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X) (CRB[p, hpos, TP, ss, rd]).turns
        (routeOriginTable X p hpos)).1).lookup off).getD (.lit [])) = .cat (.ref n 0 true) (.ref n 0 false) →
      ∀ A Y, portWordAt (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])) b =
          Y ++ (enlargedLegWord A ++ WordNode.dualWord Y) →
        (((compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]).word n).map Prod.fst).map (routeEx X).letterOf =
          Y.map (routeEx X).letterOf)
      ρ (routeExpr (decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X)
        (respellState p)).1 PHI[p, S]) 0 := by
  refine WordNodesFit.mono (fun _ J off h l a b hJ hsl n hlk A Y hb => ?_) ρ _ 0
    (wordNodesFit_stripAt (routeStripL X) Tl Xc ws ρ _)
  obtain ⟨s, t, hst, -, rfl⟩ := stripAt_mapAddr (routeStripL X) (fun q => (phiOf PHI[p, S] q.1, q.2))
    (decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) (respellState p)).1
    off l a b (h l a b hJ hsl)
  exact routeStrip_farWord X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd hst hlk hb

end Route

end CutGraph

/-! ## At the reached word subdivisions of a core -/

section Visits

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  {R : RecordDatum L} {readers : Fin R₀.letters → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}

/-- **A condition at the word nodes below the root of a core holds at the table of every reached visit whose node is
a table followed by a second arm**, at the right lift and the offset of the visit (`wordNodesFit_coreReached`). -/
theorem coreReached_tableFit {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type}
    [CommGroup Λ] {val : Λ →* L.Kˣ} {N q : ℕ} (Wk : CoreWalk R R₀.signature H d mv (Fin N → Fin q))
    (Ev : CoreEval Wk M hsize Λ val) (leafL : ℕ → Bool) (nC : ℕ) (carries : Fin R₀.signature.coupons → Bool)
    (houtP : ∀ g, Wk.outP g = EvenProg.outPC T X ws g) {Q : H → CExpr R₀.signature → ℕ → Prop}
    {p₀ : CoreVisit.Of Wk × ℕ × ℕ} (hfit : WordNodesFit T X ws Q p₀.1.row.ρ p₀.1.row.node p₀.1.row.off) :
    ∀ w tv st' l a b g, CoreReachedAt Wk Ev leafL nC carries p₀ (w, tv, st') →
      w.row.node = .comp (.table l a b) g → Q w.row.ρ (.table l a b) w.row.off := by
  intro w tv st' l a b g hR hn
  have hW := wordNodesFit_coreReached T X ws Wk Ev leafL nC carries houtP hR hfit
  rw [hn] at hW
  exact hW.1

end Visits

end SymPlGH.Record.Direct
