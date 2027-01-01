module

public import SymPlGH.Even.Direct.OwnerLiveRoute
public import SymPlGH.Even.Direct.RecipeReadsUnsummed

/-!
# Facts of the nodes of the route at the decorated replay

Lemmas 14.23, 14.34, 14.36 and 14.37.

At the respelled state of a terminal state of the route, in the decorated replay of the route: a ribbon has its word
(`routeDeco_ribbonWord`), the ports of the nodes read old letters (`routeDeco_portsOld`), the start pieces cut the words
of their ribbons (`routeDeco_readCuts`), the coupon nodes are occurrences of empty input (`routeDeco_couponNodes`), and
the legs of the decoders of the owners pass summed letters (`routeDeco_legsSummed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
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

/-- The even datum of the route over its field. -/
abbrev routeRd :=
  (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)

/-- The expansion of the route over its even datum, with unread rail caps. -/
abbrev routeEx :=
  (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (routeRail X) (routeTableSide X).table

/-- The coupons of the route that carry a strand. -/
abbrev routeCarry :=
  (routeCouponsAt X (routeTyping X)).routeCarries (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)

/-- The summed letters of the route datum: its rail letters. -/
abbrev routeSum : Fin (routeRd X).letters → Bool := RouteCoupons.routeSm (routeKeyData X (routeTyping X))

/-- **A ribbon of the respelled state has its word in the decorated replay of the route** (Lemmas 14.23 and 14.34), when
the replay of the starts reproduces the ribbons. -/
theorem routeDeco_ribbonWord (p : MacroState) (hhist : (respellState p).StartsHistory) {e : ℕ}
    (he : e ∈ (respellState p).1.ribbonNames) :
    ((routeDeco X p).words (respellState p)).word ((routeDeco X p).addrOf (respellState p) e) =
      macroWord (respellState p).1 e := by
  obtain ⟨extra, hextra⟩ := derivedProg_eq (fun _ => routeRecipeDatum X p) (respellState p)
  refine (compressWords_word (derivedProg fun _ => routeRecipeDatum X p) wrapperAddr (respellState p)
    (fun s _ => wrapperAddr_lt_derivedProg (fun _ => routeRecipeDatum X p) (respellState p) s.1)
    (wrapperAddr_lt_derivedProg (fun _ => routeRecipeDatum X p) (respellState p) e)).trans ?_
  rw [← word_eraseDecorated, hextra, DecoProgram.word_append _ _ (wrapperAddr_lt (respellState p) e)]
  exact ribbonLetters_of_history hhist he

/-- **The ports of the respelled terminal state read old letters** in the decorated replay of the
route (Lemma 14.34): the
words of their ribbons. -/
theorem routeDeco_portsOld {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) :
    ∀ v ∈ (respellState p).1.2.2, ∀ q ∈ v.2,
      ∀ x ∈ portWordAt ((routeDeco X p).words (respellState p)) (portAt ((routeDeco X p).addrOf (respellState p)) q),
        x.1 ∈ (routeTable X (routeTyping X)).oldLetters := by
  intro v hv q hq x hx
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  have hrib := hT'.wellFormed.ports _ hv q hq
  unfold portAt portWordAt at hx
  dsimp only at hx
  rw [routeDeco_ribbonWord X p hT'.history hrib] at hx
  split_ifs at hx
  · obtain ⟨b, hb, hbx⟩ := mem_dualWord_fst hx
    rw [← hbx]
    exact hT'.oldLetters q.1 hrib b hb
  · exact hT'.oldLetters q.1 hrib x hx

/-- **The start pieces of the respelled terminal state cut the words of their ribbons** (Lemma 14.34) in the decorated
replay of the route: the letter piece of a start is one letter between the first and the last piece. -/
theorem routeDeco_readCuts {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) :
    ∀ st ∈ startPieces (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p),
      ReadCut (routeEx X) ((routeDeco X p).words (respellState p)) ((routeDeco X p).addrOf (respellState p))
        (readLetterOf (routeEx X) (routeDeco X p).progOf (routeDeco X p).addrOf (respellState p))
        (readEnd ((routeDeco X p).prog (respellState p))) st := by
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  have starts : ∀ s ∈ labelStarts (respellState p), (routeDeco X p).addrOf (respellState p) s.1 <
      ((routeDeco X p).progOf (respellState p)).length :=
    fun s _ => wrapperAddr_lt_derivedProg (fun _ => routeRecipeDatum X p) (respellState p) s.1
  have inWord : ∀ s ∈ labelStarts (respellState p),
      s.2 < ((eraseDecorated ((routeDeco X p).progOf (respellState p))).word
        ((routeDeco X p).addrOf (respellState p) s.1)).length := by
    intro s hs
    obtain ⟨he, hlt⟩ := mem_drawingStarts.mp (labelStarts_mem hs)
    rw [← compressWords_word _ _ _ starts (starts s hs), routeDeco_ribbonWord X p hT'.history he]
    exact hlt
  intro st hst
  obtain ⟨x, hx, hw⟩ := startPieces_words _ _ _ starts inWord st hst
  exact readCutAt_of_cut (routeEx X) _ st.2 _ x hx hw _

/-- **The coupon nodes of the respelled terminal state are occurrences of empty input** (Lemma 14.34): of old
labels, so not of list `1`, at their listed types, datum coupons on the words of their rows that carry no position. -/
theorem routeDeco_couponNodes {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) :
    ∀ v ∈ (respellState p).1.2.2, ∀ l, v.1 = .inl l → (routeTableSide X).NT.listOne l = false ∧
      ∃ k, (routeTableSide X).NT.occNode l
          (rowWord ((routeDeco X p).words (respellState p)) ((routeDeco X p).addrOf (respellState p)) v.2) = some k ∧
        (routeRd X).signature.input k = [] ∧
        (routeRd X).signature.output k =
          (rowWord ((routeDeco X p).words (respellState p)) ((routeDeco X p).addrOf (respellState p)) v.2).map
            (routeEx X).letterOf ∧
        routeCarry X k = false := by
  intro v hv l hl
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  have typed' := MacroState.routeTyped_respell (routeTable X (routeTyping X)) (routeTyping X) hT.wellFormed typed
  refine ⟨routeDeco_coupon X hT v hv l hl, ?_⟩
  have hold : l ∈ (routeTable X (routeTyping X)).oldLabels := by
    rcases hT'.oldNodes v hv with ⟨l', hl', hvl⟩ | ⟨recipe, hr, -⟩
    · rw [hl] at hvl
      cases hvl
      exact hl'
    · rw [hl] at hr
      cases hr
  have hrow : rowWord ((routeDeco X p).words (respellState p)) ((routeDeco X p).addrOf (respellState p)) v.2 =
      v.2.flatMap (portWord (macroWord (respellState p).1)) :=
    rowWord_drawing_at hT'.wellFormed (fun e he => routeDeco_ribbonWord X p hT'.history he) hv
  have hty := typed'.1 _ (mem_macroTypedCoupons_node hv hl) (routeTyping_listOne X (Or.inl hold))
  obtain ⟨k, hk, hin, hout, hcar⟩ := (routeCouponsAt X (routeTyping X)).routeCarries_occOf
    (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routeDatum_rangeSection X (routeTyping X))
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (routeTableSide X).table l [] _ (Or.inl hold) hty
  rw [hrow]
  exact ⟨k, hk, hin, hout, hcar⟩

/-- **The legs of the decoders of the owners of the respelled terminal state pass summed letters**
(Lemmas 14.36 and 14.37) in the decorated replay of the route: the leg of a decoder is the last letter of its target, a
rail. -/
theorem routeDeco_legsSummed {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
      CExpr.LegsSummed (routeEx X) ((routeDeco X p).words (respellState p)) (routeSum X)
        (recipeC (routeTableSide X).NT ((routeDeco X p).words (respellState p)) ((routeDeco X p).raOf (respellState p))
          ((routeDeco X p).cutsAt (respellState p)) r) := by
  intro v hv r hr
  have typed' := MacroState.routeTyped_respell (routeTable X (routeTyping X)) (routeTyping X) hT.wellFormed typed
  refine legsSummed_recipeC _ _ _ _ _ _ r fun c hc _ k b _ hb a ha => ?_
  obtain ⟨hd, c', y, hw, hy, -⟩ := decoderLeg_spec hb
  have hword := routeDeco_word X hv hr (recipeTriples_addresses r c hc).2
  rw [hword] at hw
  have hlast := routeDecoder_lastRail X typed' v hv r hr c hc hd
  have hy' : Expr.letterOf (respellState p).1.1 (c.2.2, ((respellState p).1.1.word c.2.2).length - 1) = y := by
    show ((respellState p).1.1.word c.2.2).getD _ (0, false) = y
    rw [hw]
    simp
  rw [hy'] at hlast
  simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, hy, List.map_cons, List.map_nil, List.mem_singleton] at ha
  subst ha
  exact decide_eq_true (routeRailIn X (routeTyping X) y hlast)

end Route

end SymPlGH.Record.Direct
