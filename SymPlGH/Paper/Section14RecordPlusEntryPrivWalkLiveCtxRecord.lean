module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripSiteHoles
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingMatch
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxSiteMap

/-!
# The context of the sites of a record matched along the public flow (Section 14.10; proof of Lemma 14.23)

`D⁺` and the evaluation expression, related keeping the tags of their sites (`tsitedK_root`), are the two fillings of
one context which at once has the tags of the blocks of special nodes at its holes (`CtxTags`), is matched along the
public flow from the roots (`CtxMatch`), and on whose common subterms the site map is the leaf map of the context
(`ctxAt_plus_eval`). At the roots (`ctx_plus_eval`) its holes carry the sites of the record and are the blocks of
special nodes (`Record.StripSiteCtx`), under the hypotheses of `flowMatch_plus_eval`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section CtxRecord

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool)
variable {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = P.R.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin P.R.signature.coupons → RT.Perms → TSel P.R.readerCount → TSel P.R.readerCount}
  {carries : Fin P.R.signature.coupons → Bool}
  {X X' : CompressedExpansion P.R.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr P.R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr P.R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel P.R.readerCount → TSel P.R.readerCount}
  {y y' t t' : List (Fin d)}

set_option hygiene false in
local notation "𝐒𝐒" => Record.SpecSite Cat (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K Ev r
set_option hygiene false in
local notation "𝐒𝐊" => Record.SpecSiteK Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r

/-- **A reached pair related keeping the tags of its sites is the pair of fillings of a context with the tags of its
holes, matched along the public flow, on whose common subterms the site map is the leaf map**, under the hypotheses of
`flowMatch_treach` and with the tags of `D⁺` distinct. -/
theorem ctxAt_plus_eval (r : Record) (hnd : (Record.pubTags Cat K r).Nodup)
    (h₀ : TSited (Record.specNode r) (𝐒𝐒) (Record.plusD Cat K r) (Record.pubTags Cat K r)
      (Record.evalWith Cat Ev K starts r).2 (Record.privTags Cat Ev K starts r))
    {ρ₀ : H} {σ₀ : TSel P.R.readerCount}
    (hocc : ∀ {f g f' g' : CExpr P.R.signature} {Af Ag Af' Ag' : List CToken} {τ τ' : CToken}
        {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel P.R.readerCount},
      PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t (Record.specNode r) (𝐒𝐒)
        (Record.plusD Cat K r) (Record.pubTags Cat K r) (Record.evalWith Cat Ev K starts r).2
        (Record.privTags Cat Ev K starts r) ρ₀ σ₀
        (.comp f g) (Af ++ Ag ++ [τ]) (.comp f' g') (Af' ++ Ag' ++ [τ']) vb vb' tb tb' ob ob' lo lo' ρ σ →
      TSited (Record.specNode r) (𝐒𝐒) f Af f' Af' → TSited (Record.specNode r) (𝐒𝐒) g Ag g' Ag' →
      (occReadNode carries f g || occReadLeg carries f g) = false)
    (hrefl : ∀ {c : CExpr P.R.signature} {A : List CToken} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H}
        {σ : TSel P.R.readerCount},
      PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t (Record.specNode r) (𝐒𝐒)
        (Record.plusD Cat K r) (Record.pubTags Cat K r) (Record.evalWith Cat Ev K starts r).2
        (Record.privTags Cat Ev K starts r) ρ₀ σ₀ c A c A vb vb' tb tb' ob ob' lo lo' ρ σ →
      (∀ τ ∈ A, Record.specNode r τ.1 = false) →
      SameOK X X' ws ws' letterCup letterCup' tabF tabF' c ∧
        (y.drop vb).take (nVars c) = (y'.drop vb').take (nVars c) ∧
        (t.drop tb).take (nTurns X ws letterCup c) = (t'.drop tb').take (nTurns X' ws' letterCup' c))
    (hsite : ∀ {e e' : CExpr P.R.signature} {A A' : List CToken} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H}
        {σ : TSel P.R.readerCount},
      PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t (Record.specNode r) (𝐒𝐒)
        (Record.plusD Cat K r) (Record.pubTags Cat K r) (Record.evalWith Cat Ev K starts r).2
        (Record.privTags Cat Ev K starts r) ρ₀ σ₀ e A e' A' vb vb' tb tb' ob ob' lo lo' ρ σ → 𝐒𝐒 e e' →
      SiteFrameAt T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF tabF' e e'
        ((y.drop vb).take (nVars e)) ((y'.drop vb').take (nVars e'))
        ((t.drop tb).take (nTurns X ws letterCup e)) ((t'.drop tb').take (nTurns X' ws' letterCup' e')) ρ σ) :
    ∀ {c : CExpr P.R.signature} {A : List CToken} {c' : CExpr P.R.signature} {A' : List CToken},
      TSitedK (Record.specNode r) (𝐒𝐊) c A c' A' →
      ∀ {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel P.R.readerCount},
      PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t (Record.specNode r) (𝐒𝐒)
        (Record.plusD Cat K r) (Record.pubTags Cat K r) (Record.evalWith Cat Ev K starts r).2
        (Record.privTags Cat Ev K starts r) ρ₀ σ₀ c A c' A' vb vb' tb tb' ob ob' lo lo' ρ σ →
      ∃ Kc : SiteCtx P.R.signature, Kc.fillL = c ∧ Kc.fillR = c' ∧ CtxTags (Record.specNode r) (𝐒𝐊) Kc A A' ∧
        CtxMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' Kc
          vb vb' tb tb' ρ σ ∧
        ∀ (k o : ℕ) (N : CExpr P.R.signature), (k, o, N) ∈ wordNodesFrom c' ob' lo' → Kc.OffAtR lo' o →
          ∃ k', (k', Kc.offMapR lo lo' o, N) ∈ wordNodesFrom c ob lo ∧
            Record.privSiteMap Cat Ev K starts r (k, o, N) = some (k', Kc.offMapR lo lo' o, N) := by
  have hS : ∀ d A d' A', 𝐒𝐊 d A d' A' → 𝐒𝐒 d d' := fun d A d' A' h => h.specSite
  intro c A c' A' hT
  induction hT with
  | @refl c A hlen hA =>
      intro vb vb' tb tb' ob ob' lo lo' ρ σ h
      obtain ⟨hs, hy, ht⟩ := hrefl h hA
      refine ⟨.leaf c, rfl, rfl, .leaf hlen hA, .leaf hs hy ht, fun k o N hk ho => ?_⟩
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
      have hf2 := hf.toTSited hS
      have hg2 := hg.toTSited hS
      obtain ⟨Kf, f1, f2, f3, f4, f5⟩ := ihf (.compL h hf2 hg2)
      obtain ⟨Kg, g1, g2, g3, g4, g5⟩ := ihg (.compR h hf2 hg2)
      subst f1 f2 g1 g2
      refine ⟨.comp Kf Kg, rfl, rfl, .comp τ τ' f3 g3, .comp (hocc h hf2 hg2) f4 g4, fun k o N hk ho => ?_⟩
      simp only [wordNodesFrom, List.mem_append] at hk ⊢
      rcases ho with ho | ho
      · have hr := ho.range
        simp only [SiteCtx.offMapR, if_pos hr.2]
        rcases hk with hk | hk
        · obtain ⟨k', h1, h2⟩ := f5 k o N hk ho
          exact ⟨k', Or.inl h1, h2⟩
        · have := leavesFrom_fst_bounds Kg.fillR _ (mem_leaves_of_wordNodes Kg.fillR _ _ _ hk)
          simp only at this
          omega
      · have hr := ho.range
        simp only [SiteCtx.offMapR, if_neg (show ¬ o < lo' + leafCount Kf.fillR by omega)]
        rcases hk with hk | hk
        · have := leavesFrom_fst_bounds Kf.fillR _ (mem_leaves_of_wordNodes Kf.fillR _ _ _ hk)
          simp only at this
          omega
        · obtain ⟨k', h1, h2⟩ := g5 k o N hk ho
          exact ⟨k', Or.inr h1, h2⟩
  | @tensor f g f' g' Af Ag Af' Ag' τ τ' hf hg ihf ihg =>
      intro vb vb' tb tb' ob ob' lo lo' ρ σ h
      have hf2 := hf.toTSited hS
      have hg2 := hg.toTSited hS
      obtain ⟨Kf, f1, f2, f3, f4, f5⟩ := ihf (.tensorL h hf2 hg2)
      obtain ⟨Kg, g1, g2, g3, g4, g5⟩ := ihg (.tensorR h hf2 hg2)
      subst f1 f2 g1 g2
      refine ⟨.tensor Kf Kg, rfl, rfl, .tensor τ τ' f3 g3, .tensor f4 g4, fun k o N hk ho => ?_⟩
      simp only [wordNodesFrom, List.mem_append] at hk ⊢
      rcases ho with ho | ho
      · have hr := ho.range
        simp only [SiteCtx.offMapR, if_pos hr.2]
        rcases hk with hk | hk
        · obtain ⟨k', h1, h2⟩ := f5 k o N hk ho
          exact ⟨k', Or.inl h1, h2⟩
        · have := leavesFrom_fst_bounds Kg.fillR _ (mem_leaves_of_wordNodes Kg.fillR _ _ _ hk)
          simp only at this
          omega
      · have hr := ho.range
        simp only [SiteCtx.offMapR, if_neg (show ¬ o < lo' + leafCount Kf.fillR by omega)]
        rcases hk with hk | hk
        · have := leavesFrom_fst_bounds Kf.fillR _ (mem_leaves_of_wordNodes Kf.fillR _ _ _ hk)
          simp only at this
          omega
        · obtain ⟨k', h1, h2⟩ := g5 k o N hk ho
          exact ⟨k', Or.inr h1, h2⟩
  | @site e e' B B' hs h1 h2 =>
      intro vb vb' tb tb' ob ob' lo lo' ρ σ h
      exact ⟨.hole e e', rfl, rfl, .hole hs h1 h2, .hole (hsite h (hS _ _ _ _ hs)), fun _ _ _ _ ho => ho.elim⟩

/-- **`D⁺` and the evaluation expression are the fillings of a context of the sites matched along the public flow**
(proof of Lemma 14.23): under the hypotheses of `flowMatch_plus_eval` and with the nodes below the root listed once,
there is a context whose fillings are `D⁺` and the evaluation expression, whose holes carry the sites of the record and
are the blocks of special nodes (`Record.StripSiteCtx`), matched along the public flow from the roots, on whose common
subterms the site map is the leaf map. -/
theorem ctx_plus_eval (r : Record) (hst : starts = Record.runStarts Cat K r)
    (hsome : ∀ i, Record.specNode r i = true →
      ((Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K (r.exprLegs K) (fun _ => none)
          i (r.exprs.getD i (.cup 0))).isSome ↔
        (evalNode Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) (fun _ => none) i
          (r.exprs.getD i (.cup 0))).isSome))
    (hsP : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hbelow : (r.below (r.exprs.length + 1) r.rootNode).Nodup)
    (hroot : ∀ e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0,
      SameOK X X' ws ws' letterCup letterCup' tabF tabF' e.2.2)
    {Lt : ℕ → Prop} {special : CExpr P.R.signature → CExpr P.R.signature → List (Option ℕ) × List (Option (Fin d))}
    (hSiteT : ∀ e e' l s t, 𝐒𝐒 e e' → e' = .table l s t → Lt l)
    (hV : VarsInv X ws Lt special y y' (Record.plusD Cat K r) (Record.evalWith Cat Ev K starts r).2 0 0)
    {RA RA' : RecordDatum P.L} {hr : ∀ a, RA.readerCount a ≤ d} {hr' : ∀ a, RA'.readerCount a ≤ d}
    {A : SelAlg RA} {A' : SelAlg RA'} {O : ℕ → A.Sel} {O' : ℕ → A'.Sel}
    {Q : CExpr P.R.signature → A.Sel → Prop} {Q' : CExpr P.R.signature → A'.Sel → Prop}
    (ht : t = oracleTurns hr A O (Record.plusD Cat K r) 0)
    (ht' : t' = oracleTurns hr' A' O' (Record.evalWith Cat Ev K starts r).2 0)
    (hfit : OracleFits (turnCoords X letterCup ws) A O Q (Record.plusD Cat K r) 0)
    (hfit' : OracleFits (turnCoords X' letterCup' ws') A' O' Q' (Record.evalWith Cat Ev K starts r).2 0)
    (hnode : ∀ e' e, e' ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0 →
      Record.privSiteMap Cat Ev K starts r e' = some e →
      selTurns hr' (A'.den (O' e'.1)) = selTurns hr (A.den (O e.1)))
    {ρ₀ : H} {σ₀ : TSel P.R.readerCount}
    (hocc : ∀ {f g f' g' : CExpr P.R.signature} {Af Ag Af' Ag' : List CToken} {τ τ' : CToken}
        {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel P.R.readerCount},
      PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t (Record.specNode r) (𝐒𝐒)
        (Record.plusD Cat K r) (Record.pubTags Cat K r) (Record.evalWith Cat Ev K starts r).2
        (Record.privTags Cat Ev K starts r) ρ₀ σ₀
        (.comp f g) (Af ++ Ag ++ [τ]) (.comp f' g') (Af' ++ Ag' ++ [τ']) vb vb' tb tb' ob ob' lo lo' ρ σ →
      TSited (Record.specNode r) (𝐒𝐒) f Af f' Af' → TSited (Record.specNode r) (𝐒𝐒) g Ag g' Ag' →
      (occReadNode carries f g || occReadLeg carries f g) = false)
    (hsite : ∀ {e e' : CExpr P.R.signature} {Ae Ae' : List CToken} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H}
        {σ : TSel P.R.readerCount},
      PairReachT T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t (Record.specNode r) (𝐒𝐒)
        (Record.plusD Cat K r) (Record.pubTags Cat K r) (Record.evalWith Cat Ev K starts r).2
        (Record.privTags Cat Ev K starts r) ρ₀ σ₀ e Ae e' Ae' vb vb' tb tb' ob ob' lo lo' ρ σ → 𝐒𝐒 e e' →
      SiteFrameAt T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF tabF' e e'
        ((y.drop vb).take (nVars e)) ((y'.drop vb').take (nVars e'))
        ((t.drop tb).take (nTurns X ws letterCup e)) ((t'.drop tb').take (nTurns X' ws' letterCup' e')) ρ σ) :
    ∃ Kc : SiteCtx P.R.signature, Kc.fillL = Record.plusD Cat K r ∧
      Kc.fillR = (Record.evalWith Cat Ev K starts r).2 ∧ Kc.HolesOK (𝐒𝐒) ∧ Record.StripSiteCtx Cat Ev K starts r Kc ∧
      CtxMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' Kc
        0 0 0 0 ρ₀ σ₀ ∧
      ∀ (k o : ℕ) (N : CExpr P.R.signature), (k, o, N) ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0 →
        Kc.OffAtR 0 o → ∃ k', (k', Kc.offMapR 0 0 o, N) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0 ∧
          Record.privSiteMap Cat Ev K starts r (k, o, N) = some (k', Kc.offMapR 0 0 o, N) := by
  have h₀ := tsited_root Cat Ev K starts r hst hsome hsP hsQ
  have h₀K := tsitedK_root Cat Ev K starts r hst hsome hsP hsQ
  have hnd := nodup_pubTags Cat K r hbelow
  obtain ⟨Kc, h1, h2, h3, h4, h5⟩ := ctxAt_plus_eval Cat Ev K starts (carries := carries) (y' := y') (t' := t')
    (tabF' := tabF') r hnd h₀ (ρ₀ := ρ₀) (σ₀ := σ₀) hocc
    (fun hr' hA => hrefl_plus_eval Cat Ev K starts r hnd h₀ hroot hSiteT hV ht ht' hfit hfit' hnode hr' hA)
    hsite h₀K .root
  refine ⟨Kc, h1, h2, SiteCtx.HolesOK.mono (fun d d' ⟨B, B', h⟩ => h.specSite) h3.holesOK, ?_, h4, h5⟩
  intro e e' oE oE' wE wE' hH
  obtain ⟨B, B', hs, -, -, ⟨l, rr, hw, hl⟩, ⟨l', rr', hw', hl'⟩, hm, hm'⟩ := CtxTags.hole_tags hH h3
  obtain ⟨i, hsi, hp, hq, rfl, rfl⟩ := hs
  rw [h1] at hw hm
  rw [h2] at hw' hm'
  simp only [Nat.zero_add] at hl hl'
  subst hl hl'
  have hokP := (privTags_tagOK Cat Ev K starts r hsP).1
  have hokQ := (pubTags_tagOK Cat K r hsQ).1
  refine ⟨i, hsi, hp, hq, fun k oo N hk => hm' k oo N hk, fun k oo N hk => hm k oo N hk, ?_, ?_⟩
  · refine tags_block_iff _ _ _ hokP (nodup_privTags Cat Ev K starts r hbelow) i e' ?_ l' rr' hw'
    rw [privTm_spec Cat Ev K starts r hsi, hq]; rfl
  · refine tags_block_iff _ _ _ hokQ (nodup_pubTags Cat K r hbelow) i e ?_ l rr hw
    subst hst
    rw [pubTm_spec Cat K r hsi, hp]; rfl

end CtxRecord

end SymPlGH.Paper.Section14Record
