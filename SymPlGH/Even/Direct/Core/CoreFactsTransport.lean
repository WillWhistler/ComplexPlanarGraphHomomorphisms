module

public import SymPlGH.Even.Direct.Core.CoreWordsK
public import SymPlGH.Even.Direct.StripWordsMoves
public import SymPlGH.Even.Direct.MapAddrWords
public import SymPlGH.Even.Direct.CExprMapSig
public import SymPlGH.Even.Direct.RouteCore.RouteCoreLegTies

/-!
# The island cores and their outer words along the compilation of the recipes

Lemma 14.22 (the island cores, the enlarged recursion), Lemmas 14.23 and 14.34.

An island core with independent leg addresses whose word subdivisions have their outer words (`IslandCoreCK` with
`ProbeWords`) is one:

* when translated from a respelled island core of a recipe with the outer words of its word subdivisions, its coupons
  plain tables and its words read at the addresses of the recipe (`coreFacts_translate`);
* with its ports moved to ports of a second program carrying their words (`coreFacts_mapAddr`);
* with its coupons mapped into a datum keeping the words of the coupons (`coreFacts_mapSig`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record

section Shapes

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram) {closeL localL stripL : ℕ → Bool}

/-- A composite after a local map has the outer words of its second arm. -/
theorem probeWords_comp_local {f g : CExpr S} (hl : isLocalC closeL localL f = true) :
    ProbeWords ws (isLocalC closeL localL) (isStripC stripL) (.comp f g) ↔
      ProbeWords ws (isLocalC closeL localL) (isStripC stripL) g := by
  rw [ProbeWords.eq_def]
  simp only [hl, ↓reduceIte]

/-- A word subdivision has the outer words of its strip and of its child. -/
theorem probeWords_strip {l : ℕ} {a b w₁ w₂ : ℕ × Bool} {C : CExpr S} (hloc : (closeL l || localL l) = false)
    (hsl : stripL l = true) :
    ProbeWords ws (isLocalC closeL localL) (isStripC stripL)
        (.comp (.table l a b) (.tensor (.identity w₁) (.tensor C (.identity w₂)))) ↔
      StripWords ws (CExpr.comp (.table l a b) (.tensor (.identity w₁) (.tensor C (.identity w₂)))) ∧
        ProbeWords ws (isLocalC closeL localL) (isStripC stripL) C := by
  have h1 : isLocalC closeL localL (.table l a b : CExpr S) = false := hloc
  have h2 : isStripC stripL (.comp (.table l a b) (.tensor (.identity w₁) (.tensor C (.identity w₂))) :
      CExpr S) = true := hsl
  rw [ProbeWords]
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]

/-- **A decoder leaf has the leg words of its leaves** exactly when its identity after the decoder and its cap read
words of one length. -/
theorem probeWords_decLeaf {k : Fin S.coupons} {r : ℕ} {w₀ ds ds' i e w₁ s t : ℕ × Bool} {l : ℕ} :
    ProbeWords ws (isLocalC closeL localL) (isStripC stripL)
        (.comp (.tensor (.identity w₀) (.tensor (.comp (.tensor (decoderExpr k r) (.identity ds))
          (.tensor (.identity i) (.tensor (.cap ds') (.identity e)))) (.identity w₁))) (.table l s t)) ↔
      (portWordAt ws ds').length = (portWordAt ws ds).length := by
  rw [ProbeWords.eq_def]
  simp only [isLocalC, Bool.false_eq_true, ↓reduceIte, LeafTie]

end Shapes

/-! ## Ports moved -/

section MapAddr

variable {n : ℕ} {S : CouponSignature n} {ws ws' : WordProgram} {f : ℕ × Bool → ℕ × Bool}
  {closeL localL stripL leafL : ℕ → Bool}

/-- Moving the addresses of a decoder expression moves its read address. -/
theorem decoderExpr_mapAddr (hf : ∀ q : ℕ × Bool, (f q).2 = q.2) (k : Fin S.coupons) (r : ℕ) :
    (decoderExpr k r : CExpr S).mapAddr f = decoderExpr k (f (r, false)).1 := by
  have e : f (r, false) = ((f (r, false)).1, false) := Prod.ext rfl (hf _)
  simp only [decoderExpr, CExpr.mapAddr]
  rw [e]

/-- Moving addresses keeps an enlarged expression enlarged and its probe words. -/
theorem enlarged_mapAddr (hf : ∀ q : ℕ × Bool, (f q).2 = q.2)
    (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false) {U : CExpr S}
    (hU : EnlargedCK localL stripL leafL U) :
    ProbeWords ws (isLocalC closeL localL) (isStripC stripL) U → U.PortsMoved ws ws' f →
      EnlargedCK localL stripL leafL (U.mapAddr f) ∧
        ProbeWords ws' (isLocalC closeL localL) (isStripC stripL) (U.mapAddr f) := by
  induction hU with
  | @node l s t g hl _ ih =>
      intro hp hm
      have hloc : isLocalC closeL localL (.table l s t : CExpr S) = true := by simp [isLocalC, hl]
      have hloc' : isLocalC closeL localL (.table l (f s) (f t) : CExpr S) = true := by simp [isLocalC, hl]
      obtain ⟨h1, h2⟩ := ih ((probeWords_comp_local ws hloc).mp hp) hm.2
      exact ⟨.node hl h1, (probeWords_comp_local ws' hloc').mpr h2⟩
  | tensor _ _ ihf ihg =>
      intro hp hm
      obtain ⟨f1, f2⟩ := ihf hp.1 hm.1
      obtain ⟨g1, g2⟩ := ihg hp.2 hm.2
      exact ⟨.tensor f1 g1, f2, g2⟩
  | @strip l s t w₁ w₂ C hl _ ih =>
      intro hp hm
      have hloc : (closeL l || localL l) = false := by simp [(hdisj l hl).1, (hdisj l hl).2]
      obtain ⟨hsw, hpc⟩ := (probeWords_strip ws hloc hl).mp hp
      obtain ⟨⟨hs, ht⟩, hw₁, hC, hw₂⟩ := hm
      obtain ⟨c1, c2⟩ := ih hpc hC
      refine ⟨.strip hl c1, (probeWords_strip ws' hloc hl).mpr ⟨?_, c2⟩⟩
      obtain ⟨e1, e2⟩ := hsw
      have hw₁' : portWordAt ws' (f w₁) = portWordAt ws w₁ := hw₁
      have hw₂' : portWordAt ws' (f w₂) = portWordAt ws w₂ := hw₂
      refine ⟨?_, ?_⟩
      · show portWordAt ws' (f t) = portWordAt ws' (f w₁) ++ (portWordAt ws' (f s) ++ portWordAt ws' (f w₂))
        rw [ht, hs, hw₁', hw₂']
        exact e1
      · show (portWordAt ws' (f w₁)).length = (portWordAt ws' (f w₂)).length
        rw [hw₁', hw₂']
        exact e2
  | @leaf l s t hl => exact fun _ _ => ⟨.leaf hl, trivial⟩
  | @decLeaf k r l w₀ w₁ ds ds' i e s t hl =>
      intro hp hm
      have htie := (probeWords_decLeaf ws).mp hp
      obtain ⟨⟨-, ⟨⟨-, hds⟩, -, hcap, -⟩, -⟩, -⟩ := hm
      have e' := decoderExpr_mapAddr hf k r
      simp only [CExpr.mapAddr]
      rw [e']
      refine ⟨.decLeaf hl, (probeWords_decLeaf ws').mpr ?_⟩
      have hds' : portWordAt ws' (f ds) = portWordAt ws ds := hds
      have hcap' : portWordAt ws' (f ds') = portWordAt ws ds' := hcap
      rw [hds', hcap']
      exact htie

/-- **An island core with the outer words of its word subdivisions keeps them with its ports moved** to ports of a
second program carrying their words, the moves keeping the orientations. -/
theorem coreFacts_mapAddr (hf : ∀ q : ℕ × Bool, (f q).2 = q.2)
    (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false) {J : CExpr S}
    (hJ : IslandCoreCK closeL localL stripL leafL J)
    (hp : ProbeWords ws (isLocalC closeL localL) (isStripC stripL) J) (hm : J.PortsMoved ws ws' f) :
    IslandCoreCK closeL localL stripL leafL (J.mapAddr f) ∧
      ProbeWords ws' (isLocalC closeL localL) (isStripC stripL) (J.mapAddr f) := by
  match J, hJ, hp, hm with
  | .comp (.table l a b) U, ⟨hcl, hU⟩, hp, hm =>
      have hloc : isLocalC closeL localL (.table l a b : CExpr S) = true := by simp [isLocalC, hcl]
      have hloc' : isLocalC closeL localL (.table l (f a) (f b) : CExpr S) = true := by simp [isLocalC, hcl]
      obtain ⟨h1, h2⟩ := enlarged_mapAddr hf hdisj hU ((probeWords_comp_local ws hloc).mp hp) hm.2
      exact ⟨⟨hcl, h1⟩, (probeWords_comp_local ws' hloc').mpr h2⟩

end MapAddr

/-! ## Coupons mapped -/

section MapSig

variable {n : ℕ} {S S' : CouponSignature n} (emb : Fin S.coupons → Fin S'.coupons)
  (hin : ∀ k, S'.input (emb k) = S.input k) (hout : ∀ k, S'.output (emb k) = S.output k)
  {ws : WordProgram} {closeL localL stripL leafL : ℕ → Bool}

include hin hout in
/-- Mapping the signature of a decoder expression maps its coupon. -/
theorem decoderExpr_mapSig (k : Fin S.coupons) (r : ℕ) :
    CExpr.mapSig emb (decoderExpr k r : CExpr S) = decoderExpr (emb k) r := by
  simp only [decoderExpr, CExpr.mapSig, hin, hout]

end MapSig

/-! ## Translated from the recipes -/

section Forget

variable {closeL localL stripL leafL : ℕ → Bool} {decOK : ℕ → ℕ → ℕ → Prop} {W : WordProgram}

/-- An enlarged root reading one leg word has independent leg addresses. -/
theorem enlargedRK_of_enlargedRT {U : SymPlGH.Record.Direct.Expr} (h : EnlargedRT localL stripL leafL decOK W U) :
    EnlargedRK localL stripL leafL decOK U := by
  induction h with
  | node hl _ ih => exact .node hl ih
  | tensor _ _ ihf ihg => exact .tensor ihf ihg
  | strip hl _ ih => exact .strip hl ih
  | leaf hl => exact .leaf hl
  | decLeaf hd hl _ => exact .decLeaf hd hl

/-- An island core reading one leg word has independent leg addresses. -/
theorem islandCoreRK_of_islandCoreRT {e : SymPlGH.Record.Direct.Expr}
    (h : IslandCoreRT closeL localL stripL leafL decOK W e) : IslandCoreRK closeL localL stripL leafL decOK e :=
  match e, h with
  | .comp (.coupon _ _ _) _, ⟨hcl, hU⟩ => ⟨hcl, enlargedRK_of_enlargedRT hU⟩

end Forget

section Translate

variable {n : ℕ} {S : CouponSignature n} (NT : NodeTables S) (ws W : WordProgram) (ra : ℕ → ℕ)
  {closeL localL stripL leafL : ℕ → Bool} {decOK : ℕ → ℕ → ℕ → Prop} {stripR : ℕ → Prop}
  (hone : ∀ l, closeL l = true ∨ localL l = true ∨ stripL l = true ∨ leafL l = true → NT.listOne l = true)
  (hfresh : ∀ l, closeL l = true ∨ localL l = true ∨ stripL l = true ∨ leafL l = true →
    ∀ ns nt, ∀ b ∈ NT.freshFlags l ns nt, b = false)

include hone hfresh in
/-- The coupon expression of a core label is the bare table. -/
theorem couponExpr_core {l : ℕ} (hl : closeL l = true ∨ localL l = true ∨ stripL l = true ∨ leafL l = true)
    (s t : ℕ) : couponExpr NT ws l s t = .table l (s, false) (t, false) :=
  couponExpr_of_none (hone l hl) (freshReadOf_eq_none (hfresh l hl))

include hone hfresh in
/-- **A respelled enlarged root with the outer words of its word subdivisions translates to one**, its words read at
the addresses of the recipe. -/
theorem probeWords_translate_enlarged (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false)
    (hsl : ∀ l, stripL l = true → stripR l)
    (hdec : ∀ d s t, decOK d s t → ∃ k r, couponExpr NT ws d (ra s) (ra t) = decoderExpr k r)
    {U : SymPlGH.Record.Direct.Expr} (hU : EnlargedRT localL stripL leafL decOK W U) :
    U.StripWordsR stripR W → (∀ a ∈ U.addresses, ws.word (ra a) = W.word a) →
      ProbeWords ws (isLocalC closeL localL) (isStripC stripL) (translateRecipeAt ra (couponExpr NT ws) U) := by
  induction hU with
  | @node l s t g hl _ ih =>
      intro hsw hra
      have hloc : isLocalC closeL localL (.table l (ra s, false) (ra t, false) : CExpr S) = true := by
        simp [isLocalC, hl]
      simp only [translateRecipeAt, couponExpr_core NT ws hone hfresh (Or.inr (Or.inl hl))]
      exact (probeWords_comp_local ws hloc).mpr
        (ih hsw.2.2 fun a ha => hra a (List.mem_append_right _ ha))
  | tensor _ _ ihf ihg =>
      intro hsw hra
      exact ⟨ihf hsw.1 fun a ha => hra a (List.mem_append_left _ ha),
        ihg hsw.2 fun a ha => hra a (List.mem_append_right _ ha)⟩
  | @strip l s t w₁ w₂ C hl _ ih =>
      intro hsw hra
      have hloc : (closeL l || localL l) = false := by simp [(hdisj l hl).1, (hdisj l hl).2]
      simp only [translateRecipeAt, couponExpr_core NT ws hone hfresh (Or.inr (Or.inr (Or.inl hl)))]
      refine (probeWords_strip ws hloc hl).mpr ⟨?_, ih hsw.2.2.2.1 fun a ha => hra a ?_⟩
      · obtain ⟨e1, e2⟩ := hsw.1 l s t w₁ C w₂ rfl rfl (hsl l hl)
        have hs := hra s (by simp [Expr.addresses])
        have ht := hra t (by simp [Expr.addresses])
        have h1 := hra w₁ (by simp [Expr.addresses])
        have h2 := hra w₂ (by simp [Expr.addresses])
        refine ⟨?_, ?_⟩
        · show ws.word (ra t) = ws.word (ra w₁) ++ (ws.word (ra s) ++ ws.word (ra w₂))
          rw [hs, ht, h1, h2]
          exact e1
        · show (ws.word (ra w₁)).length = (ws.word (ra w₂)).length
          rw [h1, h2]
          exact e2
      · simp [Expr.addresses, ha]
  | @leaf l s t hl =>
      intro _ _
      simp only [translateRecipeAt, couponExpr_core NT ws hone hfresh (Or.inr (Or.inr (Or.inr hl)))]
      trivial
  | @decLeaf d e₀ dw ds ds' i e l w₀ w₁ s t hd hl hw =>
      intro _ hra
      obtain ⟨k, r, hk⟩ := hdec d e₀ dw hd
      have h1 := hra ds (by simp [Expr.addresses])
      have h2 := hra ds' (by simp [Expr.addresses])
      simp only [translateRecipeAt, couponExpr_core NT ws hone hfresh (Or.inr (Or.inr (Or.inr hl))), hk]
      refine (probeWords_decLeaf ws).mpr ?_
      show (ws.word (ra ds')).length = (ws.word (ra ds)).length
      rw [h1, h2, hw]

include hone hfresh in
/-- **A respelled island core reading one leg word with the outer words of its word subdivisions translates to an
island core with them** (Lemma 14.22): its coupons plain tables, its words read at the addresses of the recipe. -/
theorem coreFacts_translate (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false)
    (hsl : ∀ l, stripL l = true → stripR l)
    (hdec : ∀ d s t, decOK d s t → ∃ k r, couponExpr NT ws d (ra s) (ra t) = decoderExpr k r)
    {e : SymPlGH.Record.Direct.Expr} (he : IslandCoreRT closeL localL stripL leafL decOK W e)
    (hsw : e.StripWordsR stripR W) (hra : ∀ a ∈ e.addresses, ws.word (ra a) = W.word a) :
    IslandCoreCK closeL localL stripL leafL (translateRecipeAt ra (couponExpr NT ws) e) ∧
      ProbeWords ws (isLocalC closeL localL) (isStripC stripL) (translateRecipeAt ra (couponExpr NT ws) e) := by
  refine ⟨islandCoreCK_translate NT ws ra hone hfresh hdec (islandCoreRK_of_islandCoreRT he), ?_⟩
  match e, he, hsw, hra with
  | .comp (.coupon l s t) U, ⟨hcl, hU⟩, hsw, hra =>
      have hloc : isLocalC closeL localL (.table l (ra s, false) (ra t, false) : CExpr S) = true := by
        simp [isLocalC, hcl]
      simp only [translateRecipeAt, couponExpr_core NT ws hone hfresh (Or.inl hcl)]
      exact (probeWords_comp_local ws hloc).mpr (probeWords_translate_enlarged NT ws W ra hone hfresh hdisj hsl hdec
        hU hsw.2.2 fun a ha => hra a (List.mem_append_right _ ha))

end Translate

end SymPlGH.Record.Direct
