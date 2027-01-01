module

public import SymPlGH.Even.Direct.Route.RouteUntypedWindows
public import SymPlGH.Even.Direct.RecordWordBridge
public import SymPlGH.Even.Direct.Route.RoutePortAddrs
public import SymPlGH.Even.Direct.PortsInRoute

/-!
# The node words of the expression of the walk carry the names of the datum

Lemmas 14.36 and 14.37 (the island probes read the node words of the cores on letters of the datum; the compilation
reads the words only at the ports of its expression), Section 14 and Lemma 14.34.

Every port of the compiled expression of the decorated replay of a state is at an address whose word carries names of
a list `names` (`addrsIn_compressReplayC_named`, `addrsIn_decoFinalW_named`), when the ribbon words and the words of
the owner recipes of the state carry them: the elimination, the closure and the read layers read the wrappers of the
ribbons (the ribbon words, or the empty word off the ribbons) and the end address (the empty word); the strand readers
the pieces of the starts (parts of the ribbon words); the owner recipes the copies of their words (`named_derivedRa`),
the legs of their decoders (the right child of the copy, `named_leg`), the pieces of the spines (`named_spine`), and the
compiled caps the pieces of their cuts (parts of the cap words); the coupon nodes of list `1` the empty word.

Moved by an address map to a program carrying the words of the port addresses at their images, the expression keeps
this (`addrsIn_mapAddr`), and every token of every subterm reads node words on the names (`tokNamed_of_addrsIn`), in
particular at the local coupons, the leaves and the strip coupons of the island cores (`tokNamed_route_local`,
`tokNamed_route_leaf`, `tokNamed_route_strip`). At the respelled terminal state of the route the ribbon words are old and
the owners read words of old letters and the letters of the strands (`routeNamed_terminal`), names of the key data of
the route.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## Addresses and tokens -/

section Addrs

variable {n : ℕ} {S : CouponSignature n}

/-- **The words at an address carry names of a list.** -/
def NamedW (names : List ℕ) (ws : WordProgram) (a : ℕ) : Prop := ∀ x ∈ ws.word a, x.1 ∈ names

/-- Addresses in two predicates are addresses in their conjunction. -/
theorem CExpr.addrsIn_and {B B' : ℕ → Prop} :
    ∀ c : CExpr S, c.AddrsIn B → c.AddrsIn B' → c.AddrsIn fun a => B a ∧ B' a
  | .occ _, _, _ => trivial
  | .read _, _, _ => trivial
  | .select _, _, _ => trivial
  | .table _ _ _, hc, hc' => ⟨⟨hc.1, hc'.1⟩, hc.2, hc'.2⟩
  | .identity _, hc, hc' => ⟨hc, hc'⟩
  | .cup _, hc, hc' => ⟨hc, hc'⟩
  | .cap _, hc, hc' => ⟨hc, hc'⟩
  | .comp f g, hc, hc' => ⟨CExpr.addrsIn_and f hc.1 hc'.1, CExpr.addrsIn_and g hc.2 hc'.2⟩
  | .tensor f g, hc, hc' => ⟨CExpr.addrsIn_and f hc.1 hc'.1, CExpr.addrsIn_and g hc.2 hc'.2⟩

/-- **Moving the addresses moves the property of the ports.** -/
theorem CExpr.addrsIn_mapAddr {B B' : ℕ → Prop} (f : ℕ × Bool → ℕ × Bool) (hf : ∀ q : ℕ × Bool, B q.1 → B' (f q).1) :
    ∀ c : CExpr S, c.AddrsIn B → (c.mapAddr f).AddrsIn B'
  | .occ _, _ => trivial
  | .read _, _ => trivial
  | .select _, _ => trivial
  | .table _ s t, hc => ⟨hf s hc.1, hf t hc.2⟩
  | .identity q, hc => hf q hc
  | .cup q, hc => hf q hc
  | .cap q, hc => hf q hc
  | .comp g h, hc => ⟨CExpr.addrsIn_mapAddr f hf g hc.1, CExpr.addrsIn_mapAddr f hf h hc.2⟩
  | .tensor g h, hc => ⟨CExpr.addrsIn_mapAddr f hf g hc.1, CExpr.addrsIn_mapAddr f hf h hc.2⟩

/-- **A subterm has its ports where the term has them.** -/
theorem CExpr.addrsIn_of_subAt {B : ℕ → Prop} {c : CExpr S} {q v : ℕ} (hc : c.AddrsIn B) :
    ∀ {J : CExpr S} {q' v' : ℕ}, EvenProg.SubAt c q v J q' v' → J.AddrsIn B := by
  intro J q' v' h
  induction h with
  | refl => exact hc
  | compL _ ih => exact ih.1
  | compR _ ih => exact ih.2
  | tens_l _ ih => exact ih.1
  | tens_r _ ih => exact ih.2

/-- **Every token of an expression with its ports at named addresses reads node words on the names.** -/
theorem CExpr.tokNamed_of_addrsIn {names : List ℕ} {ws : WordProgram} :
    ∀ c : CExpr S, c.AddrsIn (NamedW names ws) → ∀ t ∈ c.tokens, TokNamed names ws t
  | .occ _, _, t, ht => by
      simp only [CExpr.tokens, List.mem_singleton] at ht
      subst ht
      intro h
      omega
  | .read _, _, t, ht => by
      simp only [CExpr.tokens, List.mem_singleton] at ht
      subst ht
      intro h
      omega
  | .table _ _ _, hc, t, ht => by
      simp only [CExpr.tokens, List.mem_singleton] at ht
      subst ht
      exact fun _ _ => ⟨hc.1, fun _ => hc.2⟩
  | .identity _, hc, t, ht => by
      simp only [CExpr.tokens, List.mem_singleton] at ht
      subst ht
      exact fun _ _ => ⟨hc, fun h => by simp at h⟩
  | .cup _, hc, t, ht => by
      simp only [CExpr.tokens, List.mem_singleton] at ht
      subst ht
      exact fun _ _ => ⟨hc, fun h => by simp at h⟩
  | .cap _, hc, t, ht => by
      simp only [CExpr.tokens, List.mem_singleton] at ht
      subst ht
      exact fun _ _ => ⟨hc, fun h => by simp at h⟩
  | .select _, _, t, ht => by
      simp only [CExpr.tokens, List.mem_cons, List.mem_map] at ht
      rcases ht with rfl | ⟨a, -, rfl⟩
      · intro _ h
        simp at h
      · intro _ h
        simp at h
  | .comp f g, hc, t, ht => by
      simp only [CExpr.tokens, List.mem_append, List.mem_singleton] at ht
      rcases ht with (ht | ht) | rfl
      · exact CExpr.tokNamed_of_addrsIn f hc.1 t ht
      · exact CExpr.tokNamed_of_addrsIn g hc.2 t ht
      · intro _ h
        simp at h
  | .tensor f g, hc, t, ht => by
      simp only [CExpr.tokens, List.mem_append, List.mem_singleton] at ht
      rcases ht with (ht | ht) | rfl
      · exact CExpr.tokNamed_of_addrsIn f hc.1 t ht
      · exact CExpr.tokNamed_of_addrsIn g hc.2 t ht
      · intro _ h
        simp at h

variable {names : List ℕ} {ws : WordProgram} {c : CExpr S} (hc : c.AddrsIn (NamedW names ws))
include hc

/-- The local coupons of the island cores read node words on the names. -/
theorem tokNamed_addrs_local (closeL localL : ℕ → Bool) :
    ∀ f g q v, EvenProg.SubAt c 0 0 (.comp f g) q v → isLocalC closeL localL f = true →
      ∀ t ∈ f.tokens, TokNamed names ws t :=
  fun f _ _ _ h _ => CExpr.tokNamed_of_addrsIn f (CExpr.addrsIn_of_subAt hc h).1

/-- The leaves of the island cores read node words on the names. -/
theorem tokNamed_addrs_leaf (leafL : ℕ → Bool) :
    ∀ s q v, EvenProg.SubAt c 0 0 s q v → isLeafC leafL s = true → ∀ t ∈ s.tokens, TokNamed names ws t :=
  fun s _ _ h _ => CExpr.tokNamed_of_addrsIn s (CExpr.addrsIn_of_subAt hc h)

/-- The strip coupons of the island cores read node words on the names. -/
theorem tokNamed_addrs_strip (stripL : ℕ → Bool) :
    ∀ f w₁ C w₂ q v, EvenProg.SubAt c 0 0 (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) q v →
      isStripC stripL (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) = true →
      ∀ t ∈ f.tokens, TokNamed names ws t :=
  fun f _ _ _ _ _ h _ => CExpr.tokNamed_of_addrsIn f (CExpr.addrsIn_of_subAt hc h).1

end Addrs

/-! ## The ports of the compiled expression of the decorated replay -/

section Derived

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature)
  (dd : MacroState → RecipeDatum) (p : MacroState) (names : List ℕ)

local notation "WS" => compressWords (derivedProg dd) wrapperAddr p

/-- Address zero carries names. -/
theorem named_zero : NamedW names WS 0 := by
  intro x hx
  have hz : (WS).word 0 = [] := by
    unfold compressWords
    rw [← word_eraseDecorated, word_compressDeco_zero]
    rfl
  rw [hz] at hx
  cases hx

/-- The appended address carries names. -/
theorem named_end : NamedW names WS (derivedProg dd p).length := by
  intro x hx
  rw [compressWords_empty _ _ p fun s _ => wrapperAddr_lt_derivedProg dd p s.1] at hx
  cases hx

variable {dd p names}

/-- The wrapper address of a ribbon carries names. -/
theorem named_wrapper (hhist : p.StartsHistory)
    (hrib : ∀ e ∈ p.1.ribbonNames, ∀ a ∈ macroWord p.1 e, a.1 ∈ names) (e : ℕ) : NamedW names WS (wrapperAddr p e) := by
  by_cases he : e ∈ p.1.2.1.map Prod.fst
  · intro x hx
    rw [words_wrapperAddr dd hhist he] at hx
    exact hrib e he x hx
  · have h0 : wrapperAddr p e = 0 := by simp [wrapperAddr, he]
    rw [h0]
    exact named_zero dd p names

/-- The derived read address of a recipe address carries names. -/
theorem named_derivedRa {w : ℕ} (hw : w ∈ recipeAddrs p) (hn : ∀ a ∈ p.1.1.word w, a.1 ∈ names) :
    NamedW names WS (derivedRa dd p w) := by
  intro x hx
  have e : (WS).word (derivedRa dd p w) = p.1.1.word w := by
    unfold compressWords
    rw [← word_eraseDecorated, word_derivedRa dd p hw, List.map_map]
    exact map_fst_recipeLabelled _ _ _
  rw [e] at hx
  exact hn x hx

/-- The right child of a recipe address carries names. -/
theorem named_leg {t : ℕ} (ht : t ∈ recipeAddrs p) (hn : ∀ a ∈ p.1.1.word t, a.1 ∈ names) {c r : ℕ}
    (hcr : (WS).getD (derivedRa dd p t) .empty = .cat c r) : NamedW names WS r := by
  have hroot := named_derivedRa (dd := dd) ht hn
  have hcr0 := hcr
  have hg : (WS).getD (derivedRa dd p t) .empty = copyRootNode p.1.1 t (derivedRa dd p t) :=
    TrackW.getD_derived_root dd p ht
  rw [hg] at hcr
  unfold copyRootNode at hcr
  have hr : r = derivedRa dd p t ∨ r < derivedRa dd p t := by
    cases hn' : p.1.1.getD t .empty with
    | cat c0 r0 =>
        rw [hn'] at hcr
        simp only [WordNode.cat.injEq] at hcr
        rw [← hcr.2]
        by_cases hr0 : r0 < t
        · rw [ite_eq_left hr0]
          by_cases hR : derivedRa dd p t = 0
          · left
            omega
          · right
            omega
        · rw [ite_eq_right hr0]
          exact Or.inl rfl
    | empty => rw [hn'] at hcr; exact absurd hcr (by simp)
    | letter x d => rw [hn'] at hcr; exact absurd hcr (by simp)
    | dual x => rw [hn'] at hcr; exact absurd hcr (by simp)
  rcases hr with rfl | hr
  · exact hroot
  · intro x hx
    have hlt : derivedRa dd p t < (WS).length := by
      unfold compressWords
      rw [eraseDecorated, List.length_mapIdx]
      obtain ⟨extra, he⟩ := compressDeco_derived_ext dd p
      rw [he, List.length_append, List.length_append]
      have := derivedRa_lt_derivedProg dd p t
      omega
    refine hroot x ?_
    rw [WordProgram.word_node _ hlt, hcr0]
    simp only [WordNode.read, hr, ↓reduceIte, List.mem_append]
    exact Or.inr hx

/-- The spine pieces of a recipe address carry names. -/
theorem named_spine {t : ℕ} (ht : t ∈ recipeAddrs p) (hn : ∀ a ∈ p.1.1.word t, a.1 ∈ names) {c : ℕ}
    (hc : c ∈ spinePieces WS (derivedRa dd p t)) : NamedW names WS c := by
  intro x hx
  refine named_derivedRa (dd := dd) ht hn x ?_
  rw [← flatMap_spinePieces]
  exact List.mem_flatMap.mpr ⟨c, hc, hx⟩

/-- **Every port of the compiled expression of the decorated replay is at a named address** (Lemmas 14.36 and 14.37),
when the coupon nodes of list `1` are the identity of the empty word, the ribbon words carry the names and the owners
read words carrying them. -/
theorem addrsIn_compressReplayC_named {K : Type} [Field K] [StarRing K] (X : CompressedExpansion R.signature)
    (T : ReplayTable K) (hL : ∀ ws addr l row, NT.listOneNode ws addr l row = .identity (0, false))
    (hhist : p.StartsHistory) (hrib : ∀ e ∈ p.1.ribbonNames, ∀ a ∈ macroWord p.1 e, a.1 ∈ names)
    (hrec : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ w ∈ r.addresses, ∀ a ∈ p.1.1.word w, a.1 ∈ names) :
    (compressReplayC X NT T (derivedProg dd) wrapperAddr (derivedRa dd) (decoCapOf NT (derivedDeco NT dd)) p).AddrsIn
      (NamedW names WS) := by
  unfold compressReplayC
  refine addrsIn_closeNodes _ (named_end dd p names) _ fun x hx =>
    (nodesAddrsIn_eliminate _ (wrapperAddr p) (named_end dd p names) _ _ ?_ x hx).1
  intro y hy
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
  refine ⟨?_, fun q _ => named_wrapper hhist hrib q.1⟩
  unfold nodeExprReadsC
  have hsub := startPieces_mem (derivedProg dd) wrapperAddr p fun s _ => wrapperAddr_lt_derivedProg dd p s.1
  refine addrsIn_withReads _ _ _ _ (named_end dd p names) v.2 (fun q _ => named_wrapper hhist hrib q.1) _
    (fun st hst => ?_) _ ?_
  · have hw := named_wrapper (dd := dd) hhist hrib st.1.1
    refine ⟨fun x hx => hw x (hsub st hst x ?_), fun x hx => hw x (hsub st hst x ?_),
      fun x hx => hw x (hsub st hst x ?_)⟩
    · exact List.mem_append_left _ (List.mem_append_left _ hx)
    · exact List.mem_append_left _ (List.mem_append_right _ hx)
    · exact List.mem_append_right _ hx
  refine addrsIn_nodeExprC NT T _ _ _ _ _ v (fun l => by rw [hL]; exact named_zero dd p names)
    (named_zero dd p names) fun r hr => ?_
  have hmem := TrackW.mem_recipeAddrs_of_vertex p hv hr
  have hn := hrec v hv r hr
  refine addrsIn_translateRecipeCut _ _ _ r (fun w hw => named_derivedRa (hmem w hw) (hn w hw))
    (fun l s t hs ht => ?_) (fun w hw => ?_)
  · exact addrsIn_couponExpr NT _ l _ _ (named_derivedRa (hmem s hs) (hn s hs))
      (named_derivedRa (hmem t ht) (hn t ht))
      (fun c r hcr => named_leg (hmem t ht) (hn t ht) hcr)
      (fun c hc => named_spine (hmem s hs) (hn s hs) hc)
      (fun c hc => named_spine (hmem t ht) (hn t ht) hc)
  · refine addrsIn_cutCap _ (named_derivedRa (hmem w hw) (hn w hw)) _ fun t ht => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
    obtain ⟨k, t'⟩ := c
    obtain ⟨e1, e2, e3⟩ := words_derivedCutsAt dd p (hmem w hw) hc
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · rw [e1] at hx
      exact hn w hw x (List.mem_of_mem_take hx)
    · rw [e2] at hx
      exact hn w hw x (List.mem_of_mem_take (List.mem_of_mem_drop hx))
    · rw [e3] at hx
      exact hn w hw x (List.mem_of_mem_drop hx)

/-- **Every port of the instrumented compiled expression of the decorated replay is at a named address.** -/
theorem addrsIn_decoFinalW_named {K : Type} [Field K] [StarRing K] (X : CompressedExpansion R.signature)
    (T : ReplayTable K) (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind)
    (rail : Letter → Bool) (hL : ∀ ws addr l row, NT.listOneNode ws addr l row = .identity (0, false))
    (hhist : p.StartsHistory) (hrib : ∀ e ∈ p.1.ribbonNames, ∀ a ∈ macroWord p.1 e, a.1 ∈ names)
    (hrec : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ w ∈ r.addresses, ∀ a ∈ p.1.1.word w, a.1 ∈ names) :
    (decoFinalW X NT T (derivedDeco NT dd) hpos transportLabel coreOf rail p).1.AddrsIn (NamedW names WS) := by
  unfold decoFinalW
  rw [finalW_fst]
  exact addrsIn_compressReplayC_named NT X T hL hhist hrib hrec

/-- **The expression of the walk, moved to the compressed program, has its ports at named addresses** (Lemma 14.34):
the address map moves every port address of the decorated replay to an address of the compressed program carrying its
decorated word. -/
theorem addrsIn_routeExpr_named {K : Type} [Field K] [StarRing K] (X : CompressedExpansion R.signature)
    (T : ReplayTable K) (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind)
    (rail : Letter → Bool) (hL : ∀ ws addr l row, NT.listOneNode ws addr l row = .identity (0, false))
    (hhist : p.StartsHistory) (hrib : ∀ e ∈ p.1.ribbonNames, ∀ a ∈ macroWord p.1 e, a.1 ∈ names)
    (hrec : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ w ∈ r.addresses, ∀ a ∈ p.1.1.word w, a.1 ∈ names)
    (Sh : SharedPositions R) {Pc : DecoProgram} {tab : List (ℕ × ℕ)}
    (hW : ∀ a, RoutePortAddr dd p a → a < (compressDeco (derivedProg dd) wrapperAddr p).length ∧
      KeyRuns.phiOf tab a < Pc.length ∧
      Pc.word (KeyRuns.phiOf tab a) = (compressDeco (derivedProg dd) wrapperAddr p).word a) :
    ((decoFinalW X NT T (derivedDeco NT dd) hpos transportLabel coreOf rail p).1.mapAddr
      fun q => (KeyRuns.phiOf tab q.1, q.2)).AddrsIn (NamedW names (eraseDecorated (compactProg Sh Pc))) := by
  refine CExpr.addrsIn_mapAddr _ (fun q hq => ?_) _
    (CExpr.addrsIn_and _ (addrsIn_decoFinalW_derived NT dd p X T hpos transportLabel coreOf rail hL)
      (addrsIn_decoFinalW_named NT X T hpos transportLabel coreOf rail hL hhist hrib hrec))
  obtain ⟨-, hψ, hw⟩ := hW q.1 hq.1
  intro x hx
  have e1 : (eraseDecorated (compactProg Sh Pc)).word (KeyRuns.phiOf tab q.1) = (WS).word q.1 := by
    unfold compressWords
    rw [← word_eraseDecorated, ← word_eraseDecorated, compactProg, DecoProgram.word_append _ _ hψ, hw]
  rw [e1] at hx
  exact hq.2 x hx

end Derived

/-! ## At the route -/

section Route

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping)

/-- **At a terminal state of the route the ribbon words and the words of the owners carry names of the key data**
(Section 14 and Lemmas 14.34, 14.36 and 14.37): the ribbon words are old, and the owners read words of old letters and
of the
letters of the strands. -/
theorem routeNamed_terminal {p : MacroState} (hT : TerminalState (routeTable X R) p) :
    p.StartsHistory ∧ (∀ e ∈ p.1.ribbonNames, ∀ a ∈ macroWord p.1 e, a.1 ∈ (routeKeyData X R).names) ∧
      ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ w ∈ r.addresses, ∀ a ∈ p.1.1.word w, a.1 ∈ (routeKeyData X R).names := by
  refine ⟨hT.history, fun e he a ha => routeNames_old X R _ (hT.oldLetters e he a ha), ?_⟩
  intro v hv r hr w hw a ha
  rcases hT.oldNodes v hv with ⟨l, -, hl⟩ | ⟨r', hr', -, words⟩
  · rw [hr] at hl
    cases hl
  · rw [hr] at hr'
    cases hr'
    rw [routeKeyData_names]
    rcases words w hw a ha with h | h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (by simp [h])
    · exact List.mem_append_right _ (by simp [h])

end Route

end SymPlGH.Record.Direct
