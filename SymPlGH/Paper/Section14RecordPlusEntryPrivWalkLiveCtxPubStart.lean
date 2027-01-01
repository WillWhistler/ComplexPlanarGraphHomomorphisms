module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxPubCarriers

/-!
# The public turn coordinates of the private expression from a start reader inside a hole (Section 14.10,
Lemma 14.47; Lemma 14.37)

A public chain from a reader inside a hole, through the chains inside the holes from their letters to their boundary
letters (`hsegS`, as in `letterChain_splice_start`), gives a chain with share steps of the second filling from a
corresponding start; with the starts in common subterms of `pubBranch_ctx_turnsIn`, the public branch of the
coordinate data at a carrier of a common subterm (`pubBranch_ctx_turnsInS`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Branch

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {y y' t t' : List (Fin d)} {passes passes' : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop}
  {sm : Fin R₀.letters → Bool} {tabTurns tabTurns' : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
  {K : SiteCtx R₀.signature} {ρ : H} {σ : TSel R₀.readerCount}

/-- **The public branch of the coordinate data at a carrier of a common subterm, the start reader in a common subterm
or in a hole** (Lemma 14.47): as `pubBranch_ctx_turnsIn`; a public chain from a reader inside a hole gives a
chain with share steps from a corresponding start (`letterChain_splice_start`, from the chains inside the holes from
their letters to their boundary letters `hsegS`), every corresponding start of the reader being a reader of `sv m`. -/
theorem pubBranch_ctx_turnsInS [RT.PrincipalReaders] (hlo : X'.letterOf = X.letterOf)
    (hM : CtxMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' K
      0 0 0 0 ρ σ)
    (hcross : ∀ (o : ℕ) (l : ℕ) (s t : ℕ × Bool) (j : ℕ), (o, CExpr.table l s t) ∈ leavesFrom K.fillL 0 →
      PortsEq ws ws' (CExpr.table l s t : CExpr R₀.signature) → passes l s t j →
      passes' l s t j ∧ tableCont ws' s (portWordAt ws' s).length j = tableCont ws s (portWordAt ws s).length j)
    (hfree : ∀ (z : ℕ × ℕ) (a : Fin R₀.letters), K.OffAt 0 z.1 → (z.1, CExpr.select [a]) ∈ freeSelects K.fillL 0 →
      (K.offMap 0 0 z.1, CExpr.select [a]) ∈ freeSelects K.fillR 0)
    (hseg : ∀ (e e' : CExpr R₀.signature) (vbE vbE' : ℕ) (ρE : H) (oE oE' : ℕ),
      CtxHole T X ws K 0 0 ρ 0 0 e e' vbE vbE' ρE oE oE' →
      ∀ (bu bv : Bool) (ju jv : ℕ) (u v u' v' : ℕ × ℕ) (s : List (FlowStep × Bool)),
        holeBnd ws e oE bu ju = some u → holeBnd ws e oE bv jv = some v →
        holeBnd ws' e' oE' bu ju = some u' → holeBnd ws' e' oE' bv jv = some v' →
        LetterChainIn (ws := ws) (passes := passes) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) K.fillL u s v →
        ∃ s', LetterChainS sm X' ws' letterCup' passes' tabTurns' K.fillR u' s' v' ∧
          (holeCorr T code act X' ws' ρE e' vbE' y' bv jv)⁻¹ *
              chainTransportS T code act (inPC T X' ws') (outPC T X' ws') X' ws' ρ K.fillR y' s' *
              holeCorr T code act X' ws' ρE e' vbE' y' bu ju =
            (holeCorr T code act X ws ρE e vbE y bv jv)⁻¹ *
              chainTransport T code act (inPC T X ws) (outPC T X ws) X ws ρ K.fillL y s *
              holeCorr T code act X ws ρE e vbE y bu ju)
    (htab : ∀ p l s t, (p, CExpr.table l s t) ∈ leavesFrom K.fillL 0 → tabTurns' l s t = tabTurns l s t)
    (hinjL : ∀ p l s t, (p, CExpr.table l s t) ∈ leavesFrom K.fillL 0 →
      ∀ q q', q ∈ tabTurns l s t → q' ∈ tabTurns l s t → q.2 = q'.2 → q.1 = q'.1)
    (hT : TurnsIn X' ws' letterCup' tabTurns' (CarrierAt X' ws' letterCup' K.fillR) K.fillR 0 0)
    (StartCorr : ℕ × ℕ → ℕ × ℕ → Prop)
    (hsegS : ∀ (e e' : CExpr R₀.signature) (vbE vbE' : ℕ) (ρE : H) (oE oE' : ℕ),
      CtxHole T X ws K 0 0 ρ 0 0 e e' vbE vbE' ρE oE oE' →
      ∀ (u : ℕ × ℕ) (bv : Bool) (jv : ℕ) (v v' : ℕ × ℕ) (s : List (FlowStep × Bool)),
        oE ≤ u.1 → u.1 < oE + leafCount e → holeBnd ws e oE bv jv = some v → holeBnd ws' e' oE' bv jv = some v' →
        LetterChainIn (ws := ws) (passes := passes) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) K.fillL u s v →
        ∃ u' s', StartCorr u u' ∧ LetterChainS sm X' ws' letterCup' passes' tabTurns' K.fillR u' s' v' ∧
          (holeCorr T code act X' ws' ρE e' vbE' y' bv jv)⁻¹ *
              chainTransportS T code act (inPC T X' ws') (outPC T X' ws') X' ws' ρ K.fillR y' s' =
            (holeCorr T code act X ws ρE e vbE y bv jv)⁻¹ *
              chainTransport T code act (inPC T X ws) (outPC T X ws) X ws ρ K.fillL y s)
    {kind : ℕ → LabShape RT.letters} {ps : List ℕ} {sv : ℕ → ℕ} {V : ℕ → Equiv.Perm (Σ s, Fin (RT.slots s))}
    {m : ℕ} {x' : ℕ × ℕ} (hx' : K.OffAtR 0 x'.1)
    (hturn' : (x', m) ∈ turnLetters X' ws' letterCup' tabTurns' K.fillR 0 0)
    (hcar : CarrierAt X' ws' letterCup' K.fillR x')
    (hpub : ∀ (x : ℕ × ℕ) (m₀ : ℕ), K.OffAt 0 x.1 → (x, m₀) ∈ turnLetters X ws letterCup tabTurns K.fillL 0 0 →
      K.turnMap X X' ws ws' letterCup letterCup' 0 0 0 x.1 m₀ = m →
      ∃ (x₀ : ℕ × ℕ) (s : List (FlowStep × Bool)) (v : ℕ) (xs a a' : Fin RT.letters)
        (is : Fin (RT.readerCount xs)), LetterChainOK ws passes K.fillL x₀ s x ∧
        ((K.OffAt 0 x₀.1 ∧ (x₀, v) ∈ varLetters K.fillL 0 0 ∧ sv m = K.varMap 0 0 0 x₀.1 v) ∨
          (∃ (e e' : CExpr R₀.signature) (vbE vbE' : ℕ) (ρE : H) (oE oE' : ℕ),
            CtxHole T X ws K 0 0 ρ 0 0 e e' vbE vbE' ρE oE oE' ∧ oE ≤ x₀.1 ∧ x₀.1 < oE + leafCount e ∧
            ∀ u', StartCorr x₀ u' → (u', sv m) ∈ varLetters K.fillR 0 0)) ∧
        kind (ps.getD (sv m) 0) = .reader xs ∧ (y'[sv m]?).map Fin.val = some is.val ∧
        RT.letterSort a = RT.letterSort xs ∧
        Follows (chainTransport T code act (inPC T X ws) (outPC T X ws) X ws ρ K.fillL y s) (V m) a a') :
    ∃ (x₀ x : ℕ × ℕ) (s : List (Option FlowStep × Bool)) (xs a a' : Fin RT.letters)
      (is : Fin (RT.readerCount xs)), (x₀, sv m) ∈ varLetters K.fillR 0 0 ∧
        LetterChainS sm X' ws' letterCup' passes' tabTurns' K.fillR x₀ s x ∧
        (x, m) ∈ turnLetters X' ws' letterCup' tabTurns' K.fillR 0 0 ∧ kind (ps.getD (sv m) 0) = .reader xs ∧
        (y'[sv m]?).map Fin.val = some is.val ∧ RT.letterSort a = RT.letterSort xs ∧
        Follows (chainTransportS T code act (inPC T X' ws') (outPC T X' ws') X' ws' ρ K.fillR y' s) (V m) a a' ∧
        ∀ x'', (x'', m) ∈ turnLetters X' ws' letterCup' tabTurns' K.fillR 0 0 → CarrierAt X' ws' letterCup' K.fillR x'' →
          ∃ s', LetterChainS sm X' ws' letterCup' passes' tabTurns' K.fillR x s' x'' ∧
            chainTransportS T code act (inPC T X' ws') (outPC T X' ws') X' ws' ρ K.fillR y' s' = 1 := by
  obtain ⟨x, m₀, hx, hm₀, rfl, hmm⟩ := turnLetters_ctx_rev K 0 0 0 0 (leavesOK_of_ctxMatch hM) htab x' m hx'
    hturn'
  obtain ⟨x₀, s, v, xs, a, a', is, hs, hst, hk, hy, hsa, hf⟩ := hpub x m₀ hx hm₀ hmm.symm
  obtain ⟨x₁, s', h1, h2, h4⟩ : ∃ x₁ s', (x₁, sv m) ∈ varLetters K.fillR 0 0 ∧
      LetterChainS sm X' ws' letterCup' passes' tabTurns' K.fillR x₁ s' (K.offMap 0 0 x.1, x.2) ∧
      Follows (chainTransportS T code act (inPC T X' ws') (outPC T X' ws') X' ws' ρ K.fillR y' s') (V m) a a' := by
    rcases hst with ⟨hx₀, hv, hsv⟩ | ⟨e, e', vbE, vbE', ρE, oE, oE', hH, h1, h2, hsc⟩
    · obtain ⟨s', h1, h2, -, h4⟩ := pubCoord_ctx hlo hM hcross hfree hseg htab hs hx₀ hx hv hm₀ hf
      exact ⟨_, s', hsv ▸ h1, h2, h4⟩
    · obtain ⟨u', s', hu', hs', ht'⟩ := letterChain_splice_start hlo hM hcross hfree hseg StartCorr hsegS hH x₀
        ⟨h1, h2⟩ s x _ hs (Or.inl ⟨hx, rfl⟩)
      exact ⟨u', s', hsc u' hu', hs', by rw [ht']; exact hf⟩
  refine ⟨_, _, s', xs, a, a', is, h1, h2, hturn', hk, hy, hsa, h4, fun x'' h'' hc'' => ⟨[], ?_, rfl⟩⟩
  have hinj : ∀ e, ((K.offMap 0 0 x.1, x.2).1, e) ∈ leavesFrom K.fillR 0 →
      LeafTurnsInj (X := X') (ws := ws') (letterCup := letterCup') (tabTurns := tabTurns') e := by
    intro e he
    obtain ⟨hc1, hc2⟩ := leaf_not_comp K.fillR 0 _ he
    refine leafTurnsInj_of e hc1 hc2 fun l s t hel q q' hq hq' hqq => ?_
    subst hel
    have hL := leavesFrom_ctxR K 0 0 _ _ hx' he
    rw [htab _ l s t hL] at hq hq'
    exact hinjL _ l s t hL q q' hq hq' hqq
  exact (carrier_unique_turnsIn hT hturn' h'' hcar hc'' hinj).symm

end Branch

end SymPlGH.Paper.Section14Record
