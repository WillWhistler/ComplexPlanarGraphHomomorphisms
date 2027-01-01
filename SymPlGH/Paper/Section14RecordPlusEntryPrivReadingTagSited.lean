module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingReach

/-!
# Related expressions with the tags of their tokens (Section 14.10; proof of Lemma 14.23)

The tokens of an expression are postfix (`CExpr.tokens`): a composite or a tensor product is the tokens of its arms
followed by one token. A list of tags beside the tokens splits in the same way. Two expressions with lists of tags are
**related with their tags** (`TSited`) when they are equal with equal tags naming no special node, composites or
tensor products of arms related with their tags, or a site (any tags).

The tags of the word nodes (`wtags`) of a composite or a tensor product are those of its arms, one per word node.
Along related expressions read from their roots (`PairReachT`, the tagged form of `PairReach`) the tags of the word
nodes of a reached pair are those of the roots from the word nodes of the pair (`wtags_reachT`); and the related roots
are matched along the public flow (`flowMatch_treach`), their leaves carried through no site off the sites
(`leafIn_treach`), under the hypotheses of `readInv_reach` at the reached pairs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Tags

variable {n : ℕ} {S : CouponSignature n} (spec : ℕ → Bool) (Site : CExpr S → CExpr S → Prop)

/-- **Two expressions related with the tags of their tokens**: equal with equal tags of nodes off `spec`, composites
or tensor products of arms related with their tags (the tags of the last tokens free), or a site. -/
inductive TSited : CExpr S → List CToken → CExpr S → List CToken → Prop
  | refl {c : CExpr S} {A : List CToken} : A.length = c.tokens.length → (∀ τ ∈ A, spec τ.1 = false) →
      TSited c A c A
  | comp {f g f' g' : CExpr S} {Af Ag Af' Ag' : List CToken} (τ τ' : CToken) :
      TSited f Af f' Af' → TSited g Ag g' Ag' →
      TSited (.comp f g) (Af ++ Ag ++ [τ]) (.comp f' g') (Af' ++ Ag' ++ [τ'])
  | tensor {f g f' g' : CExpr S} {Af Ag Af' Ag' : List CToken} (τ τ' : CToken) :
      TSited f Af f' Af' → TSited g Ag g' Ag' →
      TSited (.tensor f g) (Af ++ Ag ++ [τ]) (.tensor f' g') (Af' ++ Ag' ++ [τ'])
  | site {d d' : CExpr S} {A A' : List CToken} : Site d d' → A.length = d.tokens.length →
      A'.length = d'.tokens.length → TSited d A d' A'

variable {spec Site}

theorem TSited.length {c c' : CExpr S} {A A' : List CToken} (h : TSited spec Site c A c' A') :
    A.length = c.tokens.length ∧ A'.length = c'.tokens.length := by
  induction h with
  | refl h1 _ => exact ⟨h1, h1⟩
  | comp _ _ _ _ ihf ihg => simp [CExpr.tokens, ihf.1, ihg.1, ihf.2, ihg.2]
  | tensor _ _ _ _ ihf ihg => simp [CExpr.tokens, ihf.1, ihg.1, ihf.2, ihg.2]
  | site _ h1 h2 => exact ⟨h1, h2⟩

/-- **Expressions related with their tags are related.** -/
theorem TSited.sited {c c' : CExpr S} {A A' : List CToken} (h : TSited spec Site c A c' A') : Sited Site c c' := by
  induction h with
  | refl _ _ => exact .refl _
  | comp _ _ _ _ ihf ihg => exact .comp ihf ihg
  | tensor _ _ _ _ ihf ihg => exact .tensor ihf ihg
  | site hs _ _ => exact .site hs

/-- **The tags of the word nodes** of an expression with the tags of its tokens. -/
def wtags (c : CExpr S) (A : List CToken) : List CToken :=
  ((c.tokens.zip A).filter fun x => isWordTok x.1).map Prod.snd

theorem wtags_cat (f g : CExpr S) (t : CToken) (ht : isWordTok t = false) (Af Ag : List CToken) (τ : CToken)
    (hf : Af.length = f.tokens.length) (hg : Ag.length = g.tokens.length) :
    ((f.tokens ++ g.tokens ++ [t]).zip (Af ++ Ag ++ [τ]) |>.filter fun x => isWordTok x.1).map Prod.snd =
      wtags f Af ++ wtags g Ag := by
  rw [List.zip_append (by simp [hf, hg]), List.zip_append (by simp [hf, hg])]
  simp [wtags, List.filter_append, ht]

theorem wtags_comp (f g : CExpr S) (Af Ag : List CToken) (τ : CToken)
    (hf : Af.length = f.tokens.length) (hg : Ag.length = g.tokens.length) :
    wtags (.comp f g) (Af ++ Ag ++ [τ]) = wtags f Af ++ wtags g Ag :=
  wtags_cat f g _ (by simp [isWordTok, compTok]) Af Ag τ hf hg

theorem wtags_tensor (f g : CExpr S) (Af Ag : List CToken) (τ : CToken)
    (hf : Af.length = f.tokens.length) (hg : Ag.length = g.tokens.length) :
    wtags (.tensor f g) (Af ++ Ag ++ [τ]) = wtags f Af ++ wtags g Ag :=
  wtags_cat f g _ (by simp [isWordTok, tensTok]) Af Ag τ hf hg

theorem length_filter_zip_fst {α β : Type} (p : α → Bool) :
    ∀ (l : List α) (m : List β), m.length = l.length → ((l.zip m).filter fun x => p x.1).length = l.countP p
  | [], _, _ => by simp
  | _ :: _, [], h => by simp at h
  | a :: l, b :: m, h => by
      simp only [List.zip_cons_cons, List.filter_cons, List.countP_cons]
      have := length_filter_zip_fst p l m (by simpa using h)
      split_ifs with hp <;> simp [this, hp]

theorem length_wtags (c : CExpr S) (A : List CToken) (h : A.length = c.tokens.length) :
    (wtags c A).length = nWord c := by
  rw [← countP_word_tokens c, wtags, List.length_map]
  exact length_filter_zip_fst _ _ _ h

end Tags


section ReachT

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {y y' t t' : List (Fin d)} {spec : ℕ → Bool} {Site : CExpr R₀.signature → CExpr R₀.signature → Prop}

variable (T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t spec Site) in
/-- **A pair of subterms with their tags reached from the roots** along the public flow (the tagged form of
`PairReach`): the roots, or an arm of a reached composite or tensor product of arms related with their tags. -/
inductive PairReachT (c₀ : CExpr R₀.signature) (G : List CToken) (c₀' : CExpr R₀.signature) (G' : List CToken)
    (ρ₀ : H) (σ₀ : TSel R₀.readerCount) :
    CExpr R₀.signature → List CToken → CExpr R₀.signature → List CToken →
      ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → H → TSel R₀.readerCount → Prop
  | root : PairReachT c₀ G c₀' G' ρ₀ σ₀ c₀ G c₀' G' 0 0 0 0 0 0 0 0 ρ₀ σ₀
  | compL {f g f' g' : CExpr R₀.signature} {Af Ag Af' Ag' : List CToken} {τ τ' : CToken}
      {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel R₀.readerCount} :
      PairReachT c₀ G c₀' G' ρ₀ σ₀ (.comp f g) (Af ++ Ag ++ [τ]) (.comp f' g') (Af' ++ Ag' ++ [τ'])
        vb vb' tb tb' ob ob' lo lo' ρ σ →
      TSited spec Site f Af f' Af' → TSited spec Site g Ag g' Ag' →
      PairReachT c₀ G c₀' G' ρ₀ σ₀ f Af f' Af' vb vb' tb tb' ob ob' lo lo' ρ σ
  | compR {f g f' g' : CExpr R₀.signature} {Af Ag Af' Ag' : List CToken} {τ τ' : CToken}
      {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel R₀.readerCount} :
      PairReachT c₀ G c₀' G' ρ₀ σ₀ (.comp f g) (Af ++ Ag ++ [τ]) (.comp f' g') (Af' ++ Ag' ++ [τ'])
        vb vb' tb tb' ob ob' lo lo' ρ σ →
      TSited spec Site f Af f' Af' → TSited spec Site g Ag g' Ag' →
      PairReachT c₀ G c₀' G' ρ₀ σ₀ g Ag g' Ag' (vb + nVars f) (vb' + nVars f') (tb + nTurns X ws letterCup f)
        (tb' + nTurns X' ws' letterCup' f') (ob + nWord f) (ob' + nWord f') (lo + leafCount f) (lo' + leafCount f') ρ
        (flowAt T hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF ρ f vb tb y t σ)
  | tensorL {f g f' g' : CExpr R₀.signature} {Af Ag Af' Ag' : List CToken} {τ τ' : CToken}
      {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel R₀.readerCount} :
      PairReachT c₀ G c₀' G' ρ₀ σ₀ (.tensor f g) (Af ++ Ag ++ [τ]) (.tensor f' g') (Af' ++ Ag' ++ [τ'])
        vb vb' tb tb' ob ob' lo lo' ρ σ →
      TSited spec Site f Af f' Af' → TSited spec Site g Ag g' Ag' →
      PairReachT c₀ G c₀' G' ρ₀ σ₀ f Af f' Af' vb vb' tb tb' ob ob' lo lo' (permLift (outPC T X ws g) ρ)
        (T.moveSel R₀.readerCount hreaders
          (topCL code act (inPC T X ws) (outPC T X ws) g ((y.drop (vb + nVars f)).take (nVars g)) ρ)
          (permLift (inPC T X ws f) (permLift (outPC T X ws g) ρ)) (σ.take (inLen ws f)))
  | tensorR {f g f' g' : CExpr R₀.signature} {Af Ag Af' Ag' : List CToken} {τ τ' : CToken}
      {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel R₀.readerCount} :
      PairReachT c₀ G c₀' G' ρ₀ σ₀ (.tensor f g) (Af ++ Ag ++ [τ]) (.tensor f' g') (Af' ++ Ag' ++ [τ'])
        vb vb' tb tb' ob ob' lo lo' ρ σ →
      TSited spec Site f Af f' Af' → TSited spec Site g Ag g' Ag' →
      PairReachT c₀ G c₀' G' ρ₀ σ₀ g Ag g' Ag' (vb + nVars f) (vb' + nVars f') (tb + nTurns X ws letterCup f)
        (tb' + nTurns X' ws' letterCup' f') (ob + nWord f) (ob' + nWord f') (lo + leafCount f) (lo' + leafCount f') ρ
        (σ.drop (inLen ws f))

/-- **A pair reached with its tags is reached.** -/
theorem PairReachT.reach {c₀ c₀' : CExpr R₀.signature} {G G' : List CToken} {ρ₀ : H} {σ₀ : TSel R₀.readerCount}
    {c c' : CExpr R₀.signature} {A A' : List CToken} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H}
    {σ : TSel R₀.readerCount}
    (h : PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t spec Site c₀ G c₀' G' ρ₀ σ₀
      c A c' A' vb vb' tb tb' ob ob' lo lo' ρ σ) :
    PairReach T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t Site c₀ c₀' ρ₀ σ₀
      c c' vb vb' tb tb' ob ob' lo lo' ρ σ := by
  induction h with
  | root => exact .root
  | compL _ hf hg ih => exact .compL ih hf.sited hg.sited
  | compR _ hf hg ih => exact .compR ih hf.sited hg.sited
  | tensorL _ hf hg ih => exact .tensorL ih hf.sited hg.sited
  | tensorR _ hf hg ih => exact .tensorR ih hf.sited hg.sited

/-- **The tags of the word nodes of a reached pair are those of the roots from the word nodes of the pair**, the pair
related with its tags. -/
theorem wtags_reachT {c₀ c₀' : CExpr R₀.signature} {G G' : List CToken} {ρ₀ : H} {σ₀ : TSel R₀.readerCount}
    (h₀ : TSited spec Site c₀ G c₀' G')
    {c c' : CExpr R₀.signature} {A A' : List CToken} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H}
    {σ : TSel R₀.readerCount}
    (h : PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t spec Site c₀ G c₀' G' ρ₀ σ₀
      c A c' A' vb vb' tb tb' ob ob' lo lo' ρ σ) :
    TSited spec Site c A c' A' ∧ (∃ r, (wtags c₀ G).drop ob = wtags c A ++ r) ∧
      ∃ r', (wtags c₀' G').drop ob' = wtags c' A' ++ r' := by
  induction h with
  | root => exact ⟨h₀, ⟨[], by simp⟩, ⟨[], by simp⟩⟩
  | @compL f g f' g' Af Ag Af' Ag' τ τ' vb vb' tb tb' ob ob' lo lo' ρ σ _ hf hg ih =>
      obtain ⟨-, ⟨r, hr⟩, ⟨r', hr'⟩⟩ := ih
      refine ⟨hf, ⟨wtags g Ag ++ r, ?_⟩, ⟨wtags g' Ag' ++ r', ?_⟩⟩
      · rw [hr, wtags_comp f g Af Ag τ hf.length.1 hg.length.1, List.append_assoc]
      · rw [hr', wtags_comp f' g' Af' Ag' τ' hf.length.2 hg.length.2, List.append_assoc]
  | @compR f g f' g' Af Ag Af' Ag' τ τ' vb vb' tb tb' ob ob' lo lo' ρ σ _ hf hg ih =>
      obtain ⟨-, ⟨r, hr⟩, ⟨r', hr'⟩⟩ := ih
      refine ⟨hg, ⟨r, ?_⟩, ⟨r', ?_⟩⟩
      · rw [← List.drop_drop, hr, wtags_comp f g Af Ag τ hf.length.1 hg.length.1, List.append_assoc,
          ← length_wtags f Af hf.length.1, List.drop_left]
      · rw [← List.drop_drop, hr', wtags_comp f' g' Af' Ag' τ' hf.length.2 hg.length.2, List.append_assoc,
          ← length_wtags f' Af' hf.length.2, List.drop_left]
  | @tensorL f g f' g' Af Ag Af' Ag' τ τ' vb vb' tb tb' ob ob' lo lo' ρ σ _ hf hg ih =>
      obtain ⟨-, ⟨r, hr⟩, ⟨r', hr'⟩⟩ := ih
      refine ⟨hf, ⟨wtags g Ag ++ r, ?_⟩, ⟨wtags g' Ag' ++ r', ?_⟩⟩
      · rw [hr, wtags_tensor f g Af Ag τ hf.length.1 hg.length.1, List.append_assoc]
      · rw [hr', wtags_tensor f' g' Af' Ag' τ' hf.length.2 hg.length.2, List.append_assoc]
  | @tensorR f g f' g' Af Ag Af' Ag' τ τ' vb vb' tb tb' ob ob' lo lo' ρ σ _ hf hg ih =>
      obtain ⟨-, ⟨r, hr⟩, ⟨r', hr'⟩⟩ := ih
      refine ⟨hg, ⟨r, ?_⟩, ⟨r', ?_⟩⟩
      · rw [← List.drop_drop, hr, wtags_tensor f g Af Ag τ hf.length.1 hg.length.1, List.append_assoc,
          ← length_wtags f Af hf.length.1, List.drop_left]
      · rw [← List.drop_drop, hr', wtags_tensor f' g' Af' Ag' τ' hf.length.2 hg.length.2, List.append_assoc,
          ← length_wtags f' Af' hf.length.2, List.drop_left]

section Match

variable {c₀ c₀' : CExpr R₀.signature} {G G' : List CToken} {ρ₀ : H} {σ₀ : TSel R₀.readerCount}
  (hocc : ∀ {f g f' g' : CExpr R₀.signature} {Af Ag Af' Ag' : List CToken} {τ τ' : CToken}
      {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel R₀.readerCount},
    PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t spec Site c₀ G c₀' G' ρ₀ σ₀
      (.comp f g) (Af ++ Ag ++ [τ]) (.comp f' g') (Af' ++ Ag' ++ [τ']) vb vb' tb tb' ob ob' lo lo' ρ σ →
    TSited spec Site f Af f' Af' → TSited spec Site g Ag g' Ag' →
    (occReadNode carries f g || occReadLeg carries f g) = false)
  (hrefl : ∀ {c : CExpr R₀.signature} {A : List CToken} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H}
      {σ : TSel R₀.readerCount},
    PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t spec Site c₀ G c₀' G' ρ₀ σ₀
      c A c A vb vb' tb tb' ob ob' lo lo' ρ σ → (∀ τ ∈ A, spec τ.1 = false) →
    SameOK X X' ws ws' letterCup letterCup' tabF tabF' c ∧
      (y.drop vb).take (nVars c) = (y'.drop vb').take (nVars c) ∧
      (t.drop tb).take (nTurns X ws letterCup c) = (t'.drop tb').take (nTurns X' ws' letterCup' c))
  (hsite : ∀ {e e' : CExpr R₀.signature} {A A' : List CToken} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H}
      {σ : TSel R₀.readerCount},
    PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t spec Site c₀ G c₀' G' ρ₀ σ₀
      e A e' A' vb vb' tb tb' ob ob' lo lo' ρ σ → Site e e' →
    SiteAt T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF tabF' e e'
      ((y.drop vb).take (nVars e)) ((y'.drop vb').take (nVars e'))
      ((t.drop tb).take (nTurns X ws letterCup e)) ((t'.drop tb').take (nTurns X' ws' letterCup' e')) ρ σ)
include hocc hrefl hsite

theorem flowMatch_treach_at {c c' : CExpr R₀.signature} {A A' : List CToken} (h : TSited spec Site c A c' A') :
    ∀ {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel R₀.readerCount},
      PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t spec Site c₀ G c₀' G' ρ₀ σ₀
        c A c' A' vb vb' tb tb' ob ob' lo lo' ρ σ →
      FlowMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' c c'
        vb vb' tb tb' ρ σ := by
  induction h with
  | refl _ hn =>
      intro vb vb' tb tb' ob ob' lo lo' ρ σ hr
      obtain ⟨hs, hy, ht⟩ := hrefl hr hn
      exact .same hs hy ht
  | comp τ τ' hf hg ihf ihg =>
      intro vb vb' tb tb' ob ob' lo lo' ρ σ hr
      exact .comp (hocc hr hf hg) (ihf (.compL hr hf hg)) (ihg (.compR hr hf hg))
  | tensor τ τ' hf hg ihf ihg =>
      intro vb vb' tb tb' ob ob' lo lo' ρ σ hr
      exact .tensor (ihf (.tensorL hr hf hg)) (ihg (.tensorR hr hf hg))
  | site hs _ _ =>
      intro vb vb' tb tb' ob ob' lo lo' ρ σ hr
      exact .site (hsite hr hs)

/-- **Roots related with their tags are matched along the public flow**, when every reached composite is not a local
tensor read at once, every reached equal subterm agrees off the sites at the same variables and turn slots, and the
two flows agree on every reached site. -/
theorem flowMatch_treach (h₀ : TSited spec Site c₀ G c₀' G') :
    FlowMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' c₀ c₀'
      0 0 0 0 ρ₀ σ₀ :=
  flowMatch_treach_at hocc hrefl hsite h₀ .root

/-- **A leaf carried through no site of roots related with their tags lies off the sites** (`LeafIn`), under the
hypotheses of `flowMatch_treach`. -/
theorem leafIn_treach_at {c c' : CExpr R₀.signature} {A A' : List CToken} (h : TSited spec Site c A c' A') :
    ∀ {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel R₀.readerCount} {o o' p p' : ℕ},
      PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t spec Site c₀ G c₀' G' ρ₀ σ₀
        c A c' A' vb vb' tb tb' ob ob' lo lo' ρ σ → LeafPath Site c c' o o' p p' →
      LeafIn T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' c c'
        vb vb' tb tb' ρ σ o o' p p' := by
  induction h with
  | refl _ hn =>
      intro vb vb' tb tb' ob ob' lo lo' ρ σ o o' p p' hr hp
      obtain ⟨hs, hy, ht⟩ := hrefl hr hn
      obtain ⟨i, hi, rfl, rfl⟩ := hp.same
      exact .same hs hy ht hi
  | comp τ τ' hf hg ihf ihg =>
      intro vb vb' tb tb' ob ob' lo lo' ρ σ o o' p p' hr hp
      cases hp with
      | refl h1 _ _ _ => exact absurd rfl (h1 _ _)
      | compL _ hp =>
          exact .compL (hocc hr hf hg) (ihf (.compL hr hf hg) hp)
            (flowMatch_treach_at hocc hrefl hsite hg (.compR hr hf hg))
      | compR _ hp =>
          exact .compR (hocc hr hf hg) (flowMatch_treach_at hocc hrefl hsite hf (.compL hr hf hg))
            (ihg (.compR hr hf hg) hp)
  | tensor τ τ' hf hg ihf ihg =>
      intro vb vb' tb tb' ob ob' lo lo' ρ σ o o' p p' hr hp
      cases hp with
      | refl _ h2 _ _ => exact absurd rfl (h2 _ _)
      | tensorL _ hp =>
          exact .tensorL (ihf (.tensorL hr hf hg) hp) (flowMatch_treach_at hocc hrefl hsite hg (.tensorR hr hf hg))
      | tensorR _ hp =>
          exact .tensorR (flowMatch_treach_at hocc hrefl hsite hf (.tensorL hr hf hg)) (ihg (.tensorR hr hf hg) hp)
  | site hs _ _ =>
      intro vb vb' tb tb' ob ob' lo lo' ρ σ o o' p p' hr hp
      exact absurd hs hp.not_site

end Match

end ReachT

end SymPlGH.Paper.Section14Record
