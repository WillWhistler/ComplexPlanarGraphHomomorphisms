module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingTagKeptNodes
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingTagAlign
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtx

/-!
# The context of two expressions related keeping the tags of their sites (Section 14.10; proof of Lemma 14.23)

Two expressions related keeping the tags of their sites (`TSitedK`) are the two fillings of a context whose holes carry
the sites with their tags (`CtxTags`, `exists_ctxTags`). A hole of the context, reached with the numbers of the first
leaves and the first word nodes (`CtxHoleW`, given by every `CtxHole`, `ctxHoleW_of_ctxHole`), carries a site with its
tags; the tags of its word nodes are those of the fillings from its first word nodes on, and its word nodes are those of
the fillings shifted to its first word nodes and leaves (`CtxTags.hole`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Ctx

variable {n : ℕ} {S : CouponSignature n} (spec : ℕ → Bool)
  (Site : CExpr S → List CToken → CExpr S → List CToken → Prop)

/-- **A context with the tags of its two fillings**: a common subterm with equal tags of nodes off `spec`, a hole
carrying a site with its two lists of tags, composites and tensor products (the tags of the last tokens free). -/
inductive CtxTags : SiteCtx S → List CToken → List CToken → Prop
  | leaf {c : CExpr S} {A : List CToken} : A.length = c.tokens.length → (∀ τ ∈ A, spec τ.1 = false) →
      CtxTags (.leaf c) A A
  | hole {d d' : CExpr S} {A A' : List CToken} : Site d A d' A' → A.length = d.tokens.length →
      A'.length = d'.tokens.length → CtxTags (.hole d d') A A'
  | comp {f g : SiteCtx S} {Af Ag Af' Ag' : List CToken} (τ τ' : CToken) : CtxTags f Af Af' → CtxTags g Ag Ag' →
      CtxTags (.comp f g) (Af ++ Ag ++ [τ]) (Af' ++ Ag' ++ [τ'])
  | tensor {f g : SiteCtx S} {Af Ag Af' Ag' : List CToken} (τ τ' : CToken) : CtxTags f Af Af' →
      CtxTags g Ag Ag' → CtxTags (.tensor f g) (Af ++ Ag ++ [τ]) (Af' ++ Ag' ++ [τ'])

variable {spec Site}

theorem CtxTags.length {K : SiteCtx S} {A A' : List CToken} (h : CtxTags spec Site K A A') :
    A.length = K.fillL.tokens.length ∧ A'.length = K.fillR.tokens.length := by
  induction h with
  | leaf h1 _ => exact ⟨h1, h1⟩
  | hole _ h1 h2 => exact ⟨h1, h2⟩
  | comp _ _ _ _ ihf ihg =>
      simp [SiteCtx.fillL, SiteCtx.fillR, CExpr.tokens, ihf.1, ihg.1, ihf.2, ihg.2]
  | tensor _ _ _ _ ihf ihg =>
      simp [SiteCtx.fillL, SiteCtx.fillR, CExpr.tokens, ihf.1, ihg.1, ihf.2, ihg.2]

/-- **The holes of a context with tags carry sites.** -/
theorem CtxTags.holesOK {K : SiteCtx S} {A A' : List CToken} (h : CtxTags spec Site K A A') :
    K.HolesOK (fun d d' => ∃ B B', Site d B d' B') := by
  induction h with
  | leaf _ _ => trivial
  | hole hs _ _ => exact ⟨_, _, hs⟩
  | comp _ _ _ _ ihf ihg => exact ⟨ihf, ihg⟩
  | tensor _ _ _ _ ihf ihg => exact ⟨ihf, ihg⟩

/-- **Two expressions related keeping the tags of their sites are the two fillings of a context with their tags.** -/
theorem exists_ctxTags {c c' : CExpr S} {A A' : List CToken} (h : TSitedK spec Site c A c' A') :
    ∃ K : SiteCtx S, K.fillL = c ∧ K.fillR = c' ∧ CtxTags spec Site K A A' := by
  induction h with
  | refl h1 h2 => exact ⟨.leaf _, rfl, rfl, .leaf h1 h2⟩
  | comp τ τ' _ _ ihf ihg =>
      obtain ⟨Kf, h1, h2, h3⟩ := ihf
      obtain ⟨Kg, h4, h5, h6⟩ := ihg
      exact ⟨.comp Kf Kg, by simp [SiteCtx.fillL, h1, h4], by simp [SiteCtx.fillR, h2, h5], .comp τ τ' h3 h6⟩
  | tensor τ τ' _ _ ihf ihg =>
      obtain ⟨Kf, h1, h2, h3⟩ := ihf
      obtain ⟨Kg, h4, h5, h6⟩ := ihg
      exact ⟨.tensor Kf Kg, by simp [SiteCtx.fillL, h1, h4], by simp [SiteCtx.fillR, h2, h5], .tensor τ τ' h3 h6⟩
  | site hs h1 h2 => exact ⟨.hole _ _, rfl, rfl, .hole hs h1 h2⟩

/-- **A hole of a context** with the numbers of the first leaves and of the first word nodes of the two fillings and
of the hole. -/
inductive CtxHoleW : SiteCtx S → ℕ → ℕ → ℕ → ℕ → CExpr S → CExpr S → ℕ → ℕ → ℕ → ℕ → Prop
  | here {e e' : CExpr S} {o o' w w' : ℕ} : CtxHoleW (.hole e e') o o' w w' e e' o o' w w'
  | compL {f g : SiteCtx S} {o o' w w' : ℕ} {e e' : CExpr S} {oE oE' wE wE' : ℕ} :
      CtxHoleW f o o' w w' e e' oE oE' wE wE' → CtxHoleW (.comp f g) o o' w w' e e' oE oE' wE wE'
  | compR {f g : SiteCtx S} {o o' w w' : ℕ} {e e' : CExpr S} {oE oE' wE wE' : ℕ} :
      CtxHoleW g (o + leafCount f.fillL) (o' + leafCount f.fillR) (w + nWord f.fillL) (w' + nWord f.fillR) e e'
        oE oE' wE wE' → CtxHoleW (.comp f g) o o' w w' e e' oE oE' wE wE'
  | tensorL {f g : SiteCtx S} {o o' w w' : ℕ} {e e' : CExpr S} {oE oE' wE wE' : ℕ} :
      CtxHoleW f o o' w w' e e' oE oE' wE wE' → CtxHoleW (.tensor f g) o o' w w' e e' oE oE' wE wE'
  | tensorR {f g : SiteCtx S} {o o' w w' : ℕ} {e e' : CExpr S} {oE oE' wE wE' : ℕ} :
      CtxHoleW g (o + leafCount f.fillL) (o' + leafCount f.fillR) (w + nWord f.fillL) (w' + nWord f.fillR) e e'
        oE oE' wE wE' → CtxHoleW (.tensor f g) o o' w w' e e' oE oE' wE wE'

theorem mem_wordNodesFrom_shift {c : CExpr S} {k oo : ℕ} {N : CExpr S} (h : (k, oo, N) ∈ wordNodesFrom c 0 0)
    (w o : ℕ) : (w + k, o + oo, N) ∈ wordNodesFrom c w o := by
  rw [wordNodesFrom_shift c w o]
  exact List.mem_map.mpr ⟨_, h, by simp [Nat.add_comm]⟩

/-- **A hole of a context with tags carries a site with its tags at its word nodes**: the tags of the word nodes of
the two fillings are those of the hole from its first word nodes on, and the word nodes of the hole are those of the
fillings at its first word nodes and leaves. -/
theorem CtxTags.hole_tags {K : SiteCtx S} {o o' w w' : ℕ} {e e' : CExpr S} {oE oE' wE wE' : ℕ}
    (hK : CtxHoleW K o o' w w' e e' oE oE' wE wE') :
    ∀ {A A' : List CToken}, CtxTags spec Site K A A' →
      ∃ B B', Site e B e' B' ∧ B.length = e.tokens.length ∧ B'.length = e'.tokens.length ∧
        (∃ l r, wtags K.fillL A = l ++ wtags e B ++ r ∧ w + l.length = wE) ∧
        (∃ l r, wtags K.fillR A' = l ++ wtags e' B' ++ r ∧ w' + l.length = wE') ∧
        (∀ k oo N, (k, oo, N) ∈ wordNodesFrom e 0 0 → (wE + k, oE + oo, N) ∈ wordNodesFrom K.fillL w o) ∧
        (∀ k oo N, (k, oo, N) ∈ wordNodesFrom e' 0 0 → (wE' + k, oE' + oo, N) ∈ wordNodesFrom K.fillR w' o') := by
  induction hK with
  | here =>
      intro A A' h
      cases h with
      | hole hs h1 h2 =>
          exact ⟨A, A', hs, h1, h2, ⟨[], [], by simp [SiteCtx.fillL], by simp⟩,
            ⟨[], [], by simp [SiteCtx.fillR], by simp⟩, fun k oo N hk => mem_wordNodesFrom_shift hk _ _,
            fun k oo N hk => mem_wordNodesFrom_shift hk _ _⟩
  | @compL f g o o' w w' e e' oE oE' wE wE' _ ih =>
      intro A A' h
      cases h with
      | @comp _ _ Af Ag Af' Ag' τ τ' hf hg =>
          obtain ⟨B, B', hs, h1, h2, ⟨l, r, hw, hl⟩, ⟨l', r', hw', hl'⟩, hm, hm'⟩ := ih hf
          refine ⟨B, B', hs, h1, h2, ⟨l, r ++ wtags g.fillL Ag, ?_, hl⟩, ⟨l', r' ++ wtags g.fillR Ag', ?_, hl'⟩, ?_, ?_⟩
          · simp only [SiteCtx.fillL]
            rw [wtags_comp _ _ _ _ _ hf.length.1 hg.length.1, hw]; simp
          · simp only [SiteCtx.fillR]
            rw [wtags_comp _ _ _ _ _ hf.length.2 hg.length.2, hw']; simp
          · intro k oo N hk
            simp only [SiteCtx.fillL, wordNodesFrom, List.mem_append]
            exact Or.inl (hm k oo N hk)
          · intro k oo N hk
            simp only [SiteCtx.fillR, wordNodesFrom, List.mem_append]
            exact Or.inl (hm' k oo N hk)
  | @compR f g o o' w w' e e' oE oE' wE wE' _ ih =>
      intro A A' h
      cases h with
      | @comp _ _ Af Ag Af' Ag' τ τ' hf hg =>
          obtain ⟨B, B', hs, h1, h2, ⟨l, r, hw, hl⟩, ⟨l', r', hw', hl'⟩, hm, hm'⟩ := ih hg
          refine ⟨B, B', hs, h1, h2, ⟨wtags f.fillL Af ++ l, r, ?_, ?_⟩, ⟨wtags f.fillR Af' ++ l', r', ?_, ?_⟩, ?_, ?_⟩
          · simp only [SiteCtx.fillL]
            rw [wtags_comp _ _ _ _ _ hf.length.1 hg.length.1, hw]; simp
          · rw [List.length_append, length_wtags _ _ hf.length.1]; omega
          · simp only [SiteCtx.fillR]
            rw [wtags_comp _ _ _ _ _ hf.length.2 hg.length.2, hw']; simp
          · rw [List.length_append, length_wtags _ _ hf.length.2]; omega
          · intro k oo N hk
            simp only [SiteCtx.fillL, wordNodesFrom, List.mem_append]
            exact Or.inr (hm k oo N hk)
          · intro k oo N hk
            simp only [SiteCtx.fillR, wordNodesFrom, List.mem_append]
            exact Or.inr (hm' k oo N hk)
  | @tensorL f g o o' w w' e e' oE oE' wE wE' _ ih =>
      intro A A' h
      cases h with
      | @tensor _ _ Af Ag Af' Ag' τ τ' hf hg =>
          obtain ⟨B, B', hs, h1, h2, ⟨l, r, hw, hl⟩, ⟨l', r', hw', hl'⟩, hm, hm'⟩ := ih hf
          refine ⟨B, B', hs, h1, h2, ⟨l, r ++ wtags g.fillL Ag, ?_, hl⟩, ⟨l', r' ++ wtags g.fillR Ag', ?_, hl'⟩, ?_, ?_⟩
          · simp only [SiteCtx.fillL]
            rw [wtags_tensor _ _ _ _ _ hf.length.1 hg.length.1, hw]; simp
          · simp only [SiteCtx.fillR]
            rw [wtags_tensor _ _ _ _ _ hf.length.2 hg.length.2, hw']; simp
          · intro k oo N hk
            simp only [SiteCtx.fillL, wordNodesFrom, List.mem_append]
            exact Or.inl (hm k oo N hk)
          · intro k oo N hk
            simp only [SiteCtx.fillR, wordNodesFrom, List.mem_append]
            exact Or.inl (hm' k oo N hk)
  | @tensorR f g o o' w w' e e' oE oE' wE wE' _ ih =>
      intro A A' h
      cases h with
      | @tensor _ _ Af Ag Af' Ag' τ τ' hf hg =>
          obtain ⟨B, B', hs, h1, h2, ⟨l, r, hw, hl⟩, ⟨l', r', hw', hl'⟩, hm, hm'⟩ := ih hg
          refine ⟨B, B', hs, h1, h2, ⟨wtags f.fillL Af ++ l, r, ?_, ?_⟩, ⟨wtags f.fillR Af' ++ l', r', ?_, ?_⟩, ?_, ?_⟩
          · simp only [SiteCtx.fillL]
            rw [wtags_tensor _ _ _ _ _ hf.length.1 hg.length.1, hw]; simp
          · rw [List.length_append, length_wtags _ _ hf.length.1]; omega
          · simp only [SiteCtx.fillR]
            rw [wtags_tensor _ _ _ _ _ hf.length.2 hg.length.2, hw']; simp
          · rw [List.length_append, length_wtags _ _ hf.length.2]; omega
          · intro k oo N hk
            simp only [SiteCtx.fillL, wordNodesFrom, List.mem_append]
            exact Or.inr (hm k oo N hk)
          · intro k oo N hk
            simp only [SiteCtx.fillR, wordNodesFrom, List.mem_append]
            exact Or.inr (hm' k oo N hk)

/-- **A word node of the second filling with a tag of a node of `spec` lies in a hole.** -/
theorem CtxTags.special_hole {K : SiteCtx S} {A A' : List CToken} (h : CtxTags spec Site K A A') :
    ∀ {o o' w w' m : ℕ} {τ : CToken}, (wtags K.fillR A')[m]? = some τ → spec τ.1 = true →
      ∃ e e' oE oE' wE wE', CtxHoleW K o o' w w' e e' oE oE' wE wE' ∧ wE' ≤ w' + m ∧ w' + m < wE' + nWord e' := by
  induction h with
  | leaf hl hs =>
      intro o o' w w' m τ hm hτ
      have := (wtags_sublist _ _ hl).subset (List.mem_of_getElem? hm)
      rw [hs τ this] at hτ
      cases hτ
  | @hole d d' A A' hs h1 h2 =>
      intro o o' w w' m τ hm _
      have hlt : m < (wtags d' A').length := (List.getElem?_eq_some_iff.mp hm).1
      rw [length_wtags _ _ h2] at hlt
      exact ⟨d, d', o, o', w, w', .here, by omega, by omega⟩
  | @comp f g Af Ag Af' Ag' τ₀ τ₀' hf hg ihf ihg =>
      intro o o' w w' m τ hm hτ
      simp only [SiteCtx.fillR] at hm
      rw [wtags_comp _ _ _ _ _ hf.length.2 hg.length.2] at hm
      have hlf := length_wtags _ _ hf.length.2
      by_cases hmf : m < (wtags f.fillR Af').length
      · rw [List.getElem?_append_left hmf] at hm
        obtain ⟨e, e', oE, oE', wE, wE', hH, h1, h2⟩ := ihf (o := o) (o' := o') (w := w) (w' := w') hm hτ
        exact ⟨e, e', oE, oE', wE, wE', .compL hH, h1, h2⟩
      · rw [List.getElem?_append_right (by omega)] at hm
        obtain ⟨e, e', oE, oE', wE, wE', hH, h1, h2⟩ := ihg (o := o + leafCount f.fillL)
          (o' := o' + leafCount f.fillR) (w := w + nWord f.fillL) (w' := w' + nWord f.fillR) hm hτ
        refine ⟨e, e', oE, oE', wE, wE', .compR hH, ?_, ?_⟩ <;> omega
  | @tensor f g Af Ag Af' Ag' τ₀ τ₀' hf hg ihf ihg =>
      intro o o' w w' m τ hm hτ
      simp only [SiteCtx.fillR] at hm
      rw [wtags_tensor _ _ _ _ _ hf.length.2 hg.length.2] at hm
      have hlf := length_wtags _ _ hf.length.2
      by_cases hmf : m < (wtags f.fillR Af').length
      · rw [List.getElem?_append_left hmf] at hm
        obtain ⟨e, e', oE, oE', wE, wE', hH, h1, h2⟩ := ihf (o := o) (o' := o') (w := w) (w' := w') hm hτ
        exact ⟨e, e', oE, oE', wE, wE', .tensorL hH, h1, h2⟩
      · rw [List.getElem?_append_right (by omega)] at hm
        obtain ⟨e, e', oE, oE', wE, wE', hH, h1, h2⟩ := ihg (o := o + leafCount f.fillL)
          (o' := o' + leafCount f.fillR) (w := w + nWord f.fillL) (w' := w' + nWord f.fillR) hm hτ
        refine ⟨e, e', oE, oE', wE, wE', .tensorR hH, ?_, ?_⟩ <;> omega

end Ctx

section Holes

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}

/-- **A hole of a context read along the public flow is a hole with its first word nodes.** -/
theorem ctxHoleW_of_ctxHole {K : SiteCtx R₀.signature} {vb vb' : ℕ} {ρ : H} {o o' : ℕ} {e e' : CExpr R₀.signature}
    {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ} (h : CtxHole T X ws K vb vb' ρ o o' e e' vbE vbE' ρE oE oE') :
    ∀ w w' : ℕ, ∃ wE wE', CtxHoleW K o o' w w' e e' oE oE' wE wE' := by
  induction h with
  | here => exact fun w w' => ⟨w, w', .here⟩
  | compL _ ih =>
      intro w w'
      obtain ⟨wE, wE', h⟩ := ih w w'
      exact ⟨wE, wE', .compL h⟩
  | compR _ ih =>
      intro w w'
      obtain ⟨wE, wE', h⟩ := ih _ _
      exact ⟨wE, wE', .compR h⟩
  | tensorL _ ih =>
      intro w w'
      obtain ⟨wE, wE', h⟩ := ih w w'
      exact ⟨wE, wE', .tensorL h⟩
  | tensorR _ ih =>
      intro w w'
      obtain ⟨wE, wE', h⟩ := ih _ _
      exact ⟨wE, wE', .tensorR h⟩

end Holes

end SymPlGH.Paper.Section14Record
