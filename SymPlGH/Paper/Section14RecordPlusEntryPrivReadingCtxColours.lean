module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingTagKeptCtx
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingSiteColours
public import SymPlGH.Paper.Section14RecordPlusEntryValuesTurnData
public import SymPlGH.Paper.Section14RecordAssemblyConcrete

/-!
# The common leaves of a context carry the tags of ordinary nodes (Section 14.10; Lemma 14.37)

In a context related with the tags of its tokens (`CtxTags`), every word node of the first filling at a leaf of a
common subterm carries a tag naming no special node (`ctxTags_offAt_wtags`). So at the root context of `D⁺` and the
evaluation expression, a word node of `D⁺` at a common leaf has the tag of an ordinary node among the word nodes of
`D⁺` with their tags (`pubWordTags_of_offAt`); and no word node of `D⁺` whose leaf carries a letter of a turn
coordinate at a common leaf is a leaf of its own on a colour run (`kit_hnc_ctx`, the hypothesis `hnc` of the public
chains at a context).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Ctx

variable {n : ℕ} {S : CouponSignature n}

theorem SiteCtx.offAt_bounds : ∀ (K : SiteCtx S) (o p : ℕ), K.OffAt o p → o ≤ p ∧ p < o + leafCount K.fillL
  | .leaf c, o, p, h => h
  | .hole _ _, _, _, h => h.elim
  | .comp f g, o, p, h => by
      simp only [SiteCtx.OffAt] at h
      simp only [SiteCtx.fillL, leafCount]
      rcases h with h | h
      · have := SiteCtx.offAt_bounds f o p h; omega
      · have := SiteCtx.offAt_bounds g _ p h; omega
  | .tensor f g, o, p, h => by
      simp only [SiteCtx.OffAt] at h
      simp only [SiteCtx.fillL, leafCount]
      rcases h with h | h
      · have := SiteCtx.offAt_bounds f o p h; omega
      · have := SiteCtx.offAt_bounds g _ p h; omega

theorem leaf_bounds_of_mem_wordNodes (c : CExpr S) (off o : ℕ) {e : ℕ × ℕ × CExpr S}
    (he : e ∈ wordNodesFrom c off o) : o ≤ e.2.1 ∧ e.2.1 < o + leafCount c :=
  leavesFrom_fst_bounds c o (mem_leaves_of_wordNodes c off o e he)

variable {spec : ℕ → Bool} {Site : CExpr S → List CToken → CExpr S → List CToken → Prop}

/-- **A word node at a common leaf of a context related with its tags carries a tag naming no special node.** -/
theorem ctxTags_offAt_wtags {K : SiteCtx S} {A A' : List CToken} (h : CtxTags spec Site K A A') :
    ∀ (off o : ℕ) {e : ℕ × ℕ × CExpr S}, e ∈ wordNodesFrom K.fillL off o → K.OffAt o e.2.1 →
      ∃ τ, (wtags K.fillL A)[e.1 - off]? = some τ ∧ spec τ.1 = false := by
  induction h with
  | @leaf c A hl hs =>
      intro off o e he _
      have hb := lt_of_mem_wordNodesFrom c off o he
      have hlen : (wtags c A).length = nWord c := length_wtags c A hl
      have hi : e.1 - off < (wtags c A).length := by omega
      refine ⟨_, List.getElem?_eq_getElem hi, hs _ ((wtags_sublist c A hl).subset (List.getElem_mem hi))⟩
  | hole _ _ _ =>
      intro off o e _ hoff
      exact hoff.elim
  | @comp f g Af Ag Af' Ag' τ τ' hf hg ihf ihg =>
      intro off o e he hoff
      have hlf := hf.length
      have hlg := hg.length
      simp only [SiteCtx.fillL] at he ⊢
      rw [wtags_comp _ _ _ _ _ hlf.1 hlg.1]
      simp only [SiteCtx.OffAt] at hoff
      rcases List.mem_append.mp he with he' | he'
      · have hb := lt_of_mem_wordNodesFrom _ off o he'
        have hlb := leaf_bounds_of_mem_wordNodes _ off o he'
        have hoff' : f.OffAt o e.2.1 := by
          rcases hoff with h | h
          · exact h
          · have := SiteCtx.offAt_bounds g _ _ h; omega
        obtain ⟨τ₀, h1, h2⟩ := ihf off o he' hoff'
        have hlen : (wtags f.fillL Af).length = nWord f.fillL := length_wtags _ _ hlf.1
        refine ⟨τ₀, ?_, h2⟩
        rw [List.getElem?_append_left (by have := (List.getElem?_eq_some_iff.mp h1).1; omega)]
        exact h1
      · have hb := lt_of_mem_wordNodesFrom _ _ _ he'
        have hlb := leaf_bounds_of_mem_wordNodes _ _ _ he'
        have hoff' : g.OffAt (o + leafCount f.fillL) e.2.1 := by
          rcases hoff with h | h
          · have := SiteCtx.offAt_bounds f _ _ h; omega
          · exact h
        obtain ⟨τ₀, h1, h2⟩ := ihg _ _ he' hoff'
        have hlen : (wtags f.fillL Af).length = nWord f.fillL := length_wtags _ _ hlf.1
        refine ⟨τ₀, ?_, h2⟩
        rw [List.getElem?_append_right (by omega), hlen,
          show e.1 - off - nWord f.fillL = e.1 - (off + nWord f.fillL) by omega]
        exact h1
  | @tensor f g Af Ag Af' Ag' τ τ' hf hg ihf ihg =>
      intro off o e he hoff
      have hlf := hf.length
      have hlg := hg.length
      simp only [SiteCtx.fillL] at he ⊢
      rw [wtags_tensor _ _ _ _ _ hlf.1 hlg.1]
      simp only [SiteCtx.OffAt] at hoff
      rcases List.mem_append.mp he with he' | he'
      · have hlb := leaf_bounds_of_mem_wordNodes _ off o he'
        have hoff' : f.OffAt o e.2.1 := by
          rcases hoff with h | h
          · exact h
          · have := SiteCtx.offAt_bounds g _ _ h; omega
        obtain ⟨τ₀, h1, h2⟩ := ihf off o he' hoff'
        refine ⟨τ₀, ?_, h2⟩
        rw [List.getElem?_append_left (by have := (List.getElem?_eq_some_iff.mp h1).1; omega)]
        exact h1
      · have hb := lt_of_mem_wordNodesFrom _ _ _ he'
        have hlb := leaf_bounds_of_mem_wordNodes _ _ _ he'
        have hoff' : g.OffAt (o + leafCount f.fillL) e.2.1 := by
          rcases hoff with h | h
          · have := SiteCtx.offAt_bounds f _ _ h; omega
          · exact h
        obtain ⟨τ₀, h1, h2⟩ := ihg _ _ he' hoff'
        have hlen : (wtags f.fillL Af).length = nWord f.fillL := length_wtags _ _ hlf.1
        refine ⟨τ₀, ?_, h2⟩
        rw [List.getElem?_append_right (by omega), hlen,
          show e.1 - off - nWord f.fillL = e.1 - (off + nWord f.fillL) by omega]
        exact h1

end Ctx

section Plus

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- **A word node of `D⁺` at a common leaf of a context of `D⁺` related with the tags of `D⁺` carries the tag of an
ordinary node** among the word nodes of `D⁺` with their tags. -/
theorem pubWordTags_of_offAt {Site : CExpr P.R.signature → List CToken → CExpr P.R.signature → List CToken → Prop}
    (Kc : SiteCtx P.R.signature) (hL : Kc.fillL = Record.plusD Cat K r) {A' : List CToken}
    (hKt : CtxTags (Record.specNode r) Site Kc (Record.pubTags Cat K r) A')
    {e : ℕ × ℕ × CExpr P.R.signature} (he : e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0) (hoff : Kc.OffAt 0 e.2.1) :
    ∃ y ∈ Record.pubWordTags Cat K r, y.1 = e.1 ∧ Record.specNode r y.2.2.2.1 = false := by
  rw [← hL] at he
  obtain ⟨τ, hτ, hsp⟩ := ctxTags_offAt_wtags hKt 0 0 he hoff
  rw [hL, Nat.sub_zero] at hτ
  have htag := tag_wordTagsFrom ((Record.plusD Cat K r).tokens.zip (Record.pubTags Cat K r)) 0 0
  have hfst := fst_wordTagsFrom ((Record.plusD Cat K r).tokens.zip (Record.pubTags Cat K r)) 0 0
  have h1 : ((Record.pubWordTags Cat K r).map fun x => x.2.2.2)[e.1]? = some τ := by
    unfold Record.pubWordTags
    rw [htag]
    exact hτ
  rw [List.getElem?_map] at h1
  obtain ⟨y, hy, hyτ⟩ := Option.map_eq_some_iff.mp h1
  have h2 : ((Record.pubWordTags Cat K r).map Prod.fst)[e.1]? = some y.1 := by
    rw [List.getElem?_map, hy]; rfl
  unfold Record.pubWordTags at h2
  rw [hfst, List.getElem?_range'] at h2
  · refine ⟨y, List.mem_of_getElem? hy, ?_, by rw [hyτ]; exact hsp⟩
    simp only [Option.some.injEq] at h2
    omega
  · have := (List.getElem?_eq_some_iff.mp hy).1
    unfold Record.pubWordTags at this
    rw [← List.length_map (f := Prod.fst), hfst, List.length_range'] at this
    exact this

end Plus

section Kit

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B) (K : RecordKit) (r : Record)

/-- **At the kit, no word node of `D⁺` whose leaf carries a letter of a turn coordinate at a common leaf of a context
related with the tags of `D⁺` is a leaf of its own on a colour run** (the hypothesis `hnc` of the public chains at a
context). -/
theorem kit_hnc_ctx (hwt : r.WellTyped K) (hcov : r.Covered (plusCatalogue X B V) K)
    (hsQ : (((plusCatalogue X B V).plusFrom r.program ((plusCatalogue X B V).stdLegS r.program
      (Record.fwdOut (plusCatalogue X B V) K r) (Record.runStarts (plusCatalogue X B V) K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    {Site : CExpr (plusDataKit X B V).R.signature → List CToken → CExpr (plusDataKit X B V).R.signature →
      List CToken → Prop}
    (Kc : SiteCtx (plusDataKit X B V).R.signature) (hL : Kc.fillL = Record.plusD (plusCatalogue X B V) K r)
    {A' : List CToken} (hKt : CtxTags (Record.specNode r) Site Kc (Record.pubTags (plusCatalogue X B V) K r) A')
    (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)) :
    ∀ xl : ℕ × ℕ, Kc.OffAt 0 xl.1 → ∀ e ∈ wordNodesFrom (Record.plusD (plusCatalogue X B V) K r) 0 0, ∀ i,
      LeafTurn (R₀ := (plusDataKit X B V).R) (Record.tws (plusCatalogue X B V) K r) tabTurns e.2.1 e.2.2 xl i →
        ¬ Record.ColourHead (plusCatalogue X B V) K r e := by
  intro xl hoff e he i hlt
  have hx : xl.1 = e.2.1 ∧ ((∃ p, e.2.2 = .cup p ∨ e.2.2 = .cap p) ∨ ∃ l s t, e.2.2 = .table l s t) := by
    rcases hlt with ⟨p, h1, hi, hx⟩ | ⟨p, h1, hi, hx⟩ | ⟨l, s, t, p, h1, -, hx, -⟩
    · refine ⟨?_, Or.inl ⟨p, Or.inl h1⟩⟩
      have hm : xl ∈ (runTgt (Record.tws (plusCatalogue X B V) K r) e.2.2 e.2.1).map Prod.fst := by
        rw [hx, List.getD_eq_getElem _ _ hi]; exact List.mem_map_of_mem (List.getElem_mem hi)
      have := tgt_range _ _ _ _ hm
      rw [h1] at this
      simp only [leafCount] at this
      omega
    · refine ⟨?_, Or.inl ⟨p, Or.inr h1⟩⟩
      have hm : xl ∈ (runSrc (Record.tws (plusCatalogue X B V) K r) e.2.2 e.2.1).map Prod.fst := by
        rw [hx, List.getD_eq_getElem _ _ hi]; exact List.mem_map_of_mem (List.getElem_mem hi)
      have := src_range _ _ _ _ hm
      rw [h1] at this
      simp only [leafCount] at this
      omega
    · exact ⟨by rw [hx], Or.inr ⟨l, s, t, h1⟩⟩
  rw [hx.1] at hoff
  exact kit_not_colourHead_pubTag X B V K r hwt hcov hsQ he
    (pubWordTags_of_offAt (plusCatalogue X B V) K r Kc hL hKt he hoff) hx.2

end Kit

end SymPlGH.Paper.Section14Record
