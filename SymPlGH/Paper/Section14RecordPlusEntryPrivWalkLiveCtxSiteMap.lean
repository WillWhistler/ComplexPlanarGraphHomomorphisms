module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingTagAlign
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxTurns

/-!
# The site map along the context of the sites (Section 14.10, Lemma 14.47; proof of Lemma 14.23)

`D⁺` and the evaluation expression related with the tags of their tokens (`TSited`) are the two fillings of one
context (`SiteCtx`) whose common subterms are the equal subterms with tags of ordinary nodes. A word node of the
evaluation expression in a common subterm is sent by the site map (`Record.privSiteMap`) to the word node of `D⁺` with
the same node at the leaf given by the leaf map of the context (`privSiteMap_ctx`): the tag-based site map and the
context agree on the common subterms.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section SiteMapCtx

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool)
variable {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = P.R.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin P.R.signature.coupons → RT.Perms → TSel P.R.readerCount → TSel P.R.readerCount}
  {X X' : CompressedExpansion P.R.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr P.R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr P.R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel P.R.readerCount → TSel P.R.readerCount}
  {y t : List (Fin d)} {Site : CExpr P.R.signature → CExpr P.R.signature → Prop}

/-- **A reached pair related with its tags is the pair of fillings of a context on which the site map is the leaf
map** (at the roots, from `PairReachT.root`): a word node of the second subterm (numbered from its word node `ob'` and its leaf `lo'`) at a leaf of a common
subterm is sent by the site map to the word node of the first subterm with the same node at the mapped leaf. -/
theorem privSiteMap_ctxAt (r : Record) (hnd : (Record.pubTags Cat K r).Nodup)
    (h₀ : TSited (Record.specNode r) Site (Record.plusD Cat K r) (Record.pubTags Cat K r)
      (Record.evalWith Cat Ev K starts r).2 (Record.privTags Cat Ev K starts r))
    {ρ₀ : H} {σ₀ : TSel P.R.readerCount} :
    ∀ {c : CExpr P.R.signature} {A : List CToken} {c' : CExpr P.R.signature} {A' : List CToken},
      TSited (Record.specNode r) Site c A c' A' →
      ∀ {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel P.R.readerCount},
      PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t (Record.specNode r) Site
        (Record.plusD Cat K r) (Record.pubTags Cat K r) (Record.evalWith Cat Ev K starts r).2
        (Record.privTags Cat Ev K starts r) ρ₀ σ₀ c A c' A' vb vb' tb tb' ob ob' lo lo' ρ σ →
      ∃ Kc : SiteCtx P.R.signature, Kc.fillL = c ∧ Kc.fillR = c' ∧ Kc.HolesOK Site ∧
        ∀ (k o : ℕ) (N : CExpr P.R.signature), (k, o, N) ∈ wordNodesFrom c' ob' lo' → Kc.OffAtR lo' o →
          ∃ k', (k', Kc.offMapR lo lo' o, N) ∈ wordNodesFrom c ob lo ∧
            Record.privSiteMap Cat Ev K starts r (k, o, N) = some (k', Kc.offMapR lo lo' o, N) := by
  intro c A c' A' hT
  induction hT with
  | @refl c A hlen hA =>
      intro vb vb' tb tb' ob ob' lo lo' ρ σ h
      refine ⟨.leaf c, rfl, rfl, trivial, fun k o N hk ho => ?_⟩
      rw [wordNodesFrom_shift c ob' lo'] at hk
      obtain ⟨⟨k₀, o₀, N₀⟩, hk₀, he⟩ := List.mem_map.mp hk
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨-, -, hmap⟩ := privSiteMap_reach Cat Ev K starts r hnd h₀ h hA hk₀
      refine ⟨k₀ + ob, ?_, ?_⟩
      · rw [wordNodesFrom_shift c ob lo]
        exact List.mem_map.mpr ⟨_, hk₀, by simp [SiteCtx.offMapR]⟩
      · have e1 : SiteCtx.offMapR (.leaf c) lo lo' (o₀ + lo') = lo + o₀ := by simp [SiteCtx.offMapR]; omega
        rw [e1, show k₀ + ob' = ob' + k₀ by omega, show o₀ + lo' = lo' + o₀ by omega, hmap,
          show ob + k₀ = k₀ + ob by omega]
  | @comp f g f' g' Af Ag Af' Ag' τ τ' hf hg ihf ihg =>
      intro vb vb' tb tb' ob ob' lo lo' ρ σ h
      obtain ⟨Kf, f1, f2, f3, f4⟩ := ihf (.compL h hf hg)
      obtain ⟨Kg, g1, g2, g3, g4⟩ := ihg (.compR h hf hg)
      refine ⟨.comp Kf Kg, by simp [SiteCtx.fillL, f1, g1], by simp [SiteCtx.fillR, f2, g2], ⟨f3, g3⟩,
        fun k o N hk ho => ?_⟩
      simp only [wordNodesFrom, List.mem_append] at hk ⊢
      rcases ho with ho | ho
      · have hr := ho.range
        rw [f2] at hr
        simp only [SiteCtx.offMapR, f2, if_pos hr.2]
        rcases hk with hk | hk
        · obtain ⟨k', h1, h2⟩ := f4 k o N hk ho
          exact ⟨k', Or.inl h1, h2⟩
        · have := (leavesFrom_fst_bounds g' _ (mem_leaves_of_wordNodes g' _ _ _ hk))
          simp only at this
          omega
      · have hr := ho.range
        rw [g2, f2] at hr
        simp only [SiteCtx.offMapR, f2, f1, if_neg (show ¬ o < lo' + leafCount f' by omega)]
        rcases hk with hk | hk
        · have := (leavesFrom_fst_bounds f' _ (mem_leaves_of_wordNodes f' _ _ _ hk))
          simp only at this
          omega
        · have ho' : Kg.OffAtR (lo' + leafCount f') o := by rw [← f2]; exact ho
          obtain ⟨k', h1, h2⟩ := g4 k o N hk ho'
          exact ⟨k', Or.inr h1, h2⟩
  | @tensor f g f' g' Af Ag Af' Ag' τ τ' hf hg ihf ihg =>
      intro vb vb' tb tb' ob ob' lo lo' ρ σ h
      obtain ⟨Kf, f1, f2, f3, f4⟩ := ihf (.tensorL h hf hg)
      obtain ⟨Kg, g1, g2, g3, g4⟩ := ihg (.tensorR h hf hg)
      refine ⟨.tensor Kf Kg, by simp [SiteCtx.fillL, f1, g1], by simp [SiteCtx.fillR, f2, g2], ⟨f3, g3⟩,
        fun k o N hk ho => ?_⟩
      simp only [wordNodesFrom, List.mem_append] at hk ⊢
      rcases ho with ho | ho
      · have hr := ho.range
        rw [f2] at hr
        simp only [SiteCtx.offMapR, f2, if_pos hr.2]
        rcases hk with hk | hk
        · obtain ⟨k', h1, h2⟩ := f4 k o N hk ho
          exact ⟨k', Or.inl h1, h2⟩
        · have := (leavesFrom_fst_bounds g' _ (mem_leaves_of_wordNodes g' _ _ _ hk))
          simp only at this
          omega
      · have hr := ho.range
        rw [g2, f2] at hr
        simp only [SiteCtx.offMapR, f2, f1, if_neg (show ¬ o < lo' + leafCount f' by omega)]
        rcases hk with hk | hk
        · have := (leavesFrom_fst_bounds f' _ (mem_leaves_of_wordNodes f' _ _ _ hk))
          simp only at this
          omega
        · have ho' : Kg.OffAtR (lo' + leafCount f') o := by rw [← f2]; exact ho
          obtain ⟨k', h1, h2⟩ := g4 k o N hk ho'
          exact ⟨k', Or.inr h1, h2⟩
  | @site e e' A A' hs _ _ =>
      intro vb vb' tb tb' ob ob' lo lo' ρ σ _
      exact ⟨.hole e e', rfl, rfl, hs, fun _ _ _ _ ho => ho.elim⟩

end SiteMapCtx

section VarOf

/-- **The private variable of a public variable kept once** is its copy: when the private variable `j` has the source
`v` and no other private variable has it. -/
theorem privVarOf_eq_of_unique {srcs : List (Option ℕ)} {v j : ℕ} (hj : srcs[j]? = some (some v))
    (huniq : ∀ i, srcs[i]? = some (some v) → i = j) : Record.privVarOf srcs v = j :=
  huniq _ (privVarOf_spec (List.mem_of_getElem? hj))

/-- **The private variable of a variable of a common subterm is its variable in the second filling** of the context,
when the sources name it there and nowhere else. -/
theorem privVarOf_ctx {n : ℕ} {S : CouponSignature n} (Kc : SiteCtx S) (vb vb' o p v : ℕ) {srcs : List (Option ℕ)}
    (hsrc : srcs[Kc.varMap vb vb' o p v]? = some (some v))
    (huniq : ∀ i, srcs[i]? = some (some v) → i = Kc.varMap vb vb' o p v) :
    Record.privVarOf srcs v = Kc.varMap vb vb' o p v :=
  privVarOf_eq_of_unique hsrc huniq

end VarOf

end SymPlGH.Paper.Section14Record
