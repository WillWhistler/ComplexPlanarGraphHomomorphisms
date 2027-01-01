module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCarrierLeaf
public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootCarrierChains

/-!
# The public turn coordinates of the private expression at their carriers (Section 14.10, Lemma 14.47;
Lemma 14.37)

A leaf of a common subterm of the second filling of a context is the leaf of the first filling at the mapped place
(`leavesFrom_ctxR`). A turn coordinate of the second filling carried by a letter of a common subterm reading slots is
the mapped coordinate of a public coordinate (`turnLetters_ctx_rev`); when the public coordinate is reached from a
reader of a common subterm by a chain whose move follows the value of the coordinate, and the start variable and the
value of the coordinate of the second filling are the mapped variable and that value, the coordinate has a chain at
its value to its carrier, and its carrier is its only carrier at leaves reading slots (`pubBranch_ctx`): the public
branch of `IslCoordCarriers`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section LeavesR

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **A leaf of a common subterm of the second filling is the leaf of the first filling at the mapped place.** -/
theorem leavesFrom_ctxR : ∀ (K : SiteCtx R₀.signature) (o o' p' : ℕ) (e : CExpr R₀.signature), K.OffAtR o' p' →
    (p', e) ∈ leavesFrom K.fillR o' → (K.offMapR o o' p', e) ∈ leavesFrom K.fillL o
  | .leaf c, o, o', p', e, hp, h => by
      simp only [SiteCtx.OffAtR] at hp
      show (p' - o' + o, e) ∈ leavesFrom c o
      rw [leavesFrom_offShift c o' o]
      exact List.mem_map.mpr ⟨_, h, rfl⟩
  | .hole _ _, _, _, _, _, hp, _ => hp.elim
  | .comp f g, o, o', p', e, hp, h => by
      simp only [SiteCtx.fillL, SiteCtx.fillR, leavesFrom] at h ⊢
      rcases hp with hp | hp
      · have hr := hp.range
        simp only [SiteCtx.offMapR, if_pos hr.2]
        rcases List.mem_append.mp h with h | h
        · exact List.mem_append_left _ (leavesFrom_ctxR f o o' p' e hp h)
        · have := leavesFrom_fst_bounds g.fillR _ h; simp only at this; omega
      · have hr := hp.range
        simp only [SiteCtx.offMapR, if_neg (show ¬ p' < o' + leafCount f.fillR by omega)]
        rcases List.mem_append.mp h with h | h
        · have := leavesFrom_fst_bounds f.fillR _ h; simp only at this; omega
        · exact List.mem_append_right _ (leavesFrom_ctxR g _ _ p' e hp h)
  | .tensor f g, o, o', p', e, hp, h => by
      simp only [SiteCtx.fillL, SiteCtx.fillR, leavesFrom] at h ⊢
      rcases hp with hp | hp
      · have hr := hp.range
        simp only [SiteCtx.offMapR, if_pos hr.2]
        rcases List.mem_append.mp h with h | h
        · exact List.mem_append_left _ (leavesFrom_ctxR f o o' p' e hp h)
        · have := leavesFrom_fst_bounds g.fillR _ h; simp only at this; omega
      · have hr := hp.range
        simp only [SiteCtx.offMapR, if_neg (show ¬ p' < o' + leafCount f.fillR by omega)]
        rcases List.mem_append.mp h with h | h
        · have := leavesFrom_fst_bounds f.fillR _ h; simp only at this; omega
        · exact List.mem_append_right _ (leavesFrom_ctxR g _ _ p' e hp h)

end LeavesR

section Inj

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}

/-- **A leaf carries each coordinate by one letter** when it is a table, its turn slots naming their letters. -/
theorem leafTurnsInj_of (e : CExpr R₀.signature) (hc : ∀ f g, e ≠ .comp f g) (hte : ∀ f g, e ≠ .tensor f g)
    (ht : ∀ l s t, e = .table l s t →
      ∀ p p', p ∈ tabTurns l s t → p' ∈ tabTurns l s t → p.2 = p'.2 → p.1 = p'.1) :
    LeafTurnsInj (X := X) (ws := ws) (letterCup := letterCup) (tabTurns := tabTurns) e := by
  cases e with
  | cup q => exact turnLetters_cup_inj q
  | cap q => exact turnLetters_cap_inj q
  | table l s t => exact turnLetters_table_inj l s t (ht l s t rfl)
  | comp f g => exact absurd rfl (hc f g)
  | tensor f g => exact absurd rfl (hte f g)
  | _ => intro tb o x x' k h; simp [turnLetters] at h

end Inj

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

/-- **The public branch of the coordinate data at a carrier of a common subterm** (Lemma 14.47): a turn
coordinate `m` of the second filling carried by a letter `x'` of a common subterm reading slots, whose public
coordinate is reached from a reader of a common subterm by a chain whose move follows the value `V m`, the start
variable `sv m` being the mapped variable of that reader, has a chain with share steps at its value from a reader of
`sv m` to `x'`, and every carrier of `m` at a leaf reading slots is `x'`, when the letters of the leaves of the second
filling reading slots carry coordinates among their turn slots and the tables of the first filling name the letters
of their turn slots. -/
theorem pubBranch_ctx [RT.PrincipalReaders] (hlo : X'.letterOf = X.letterOf)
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
    (hlR : ∀ p e, (p, e) ∈ leavesFrom K.fillR 0 → LeafReads X' ws' letterCup' e →
      LeafTurnsIn X' ws' letterCup' tabTurns' e)
    {kind : ℕ → LabShape RT.letters} {ps : List ℕ} {sv : ℕ → ℕ} {V : ℕ → Equiv.Perm (Σ s, Fin (RT.slots s))}
    {m : ℕ} {x' : ℕ × ℕ} (hx' : K.OffAtR 0 x'.1)
    (hturn' : (x', m) ∈ turnLetters X' ws' letterCup' tabTurns' K.fillR 0 0)
    (hcar : CarrierAt X' ws' letterCup' K.fillR x')
    (hpub : ∀ (x : ℕ × ℕ) (m₀ : ℕ), K.OffAt 0 x.1 → (x, m₀) ∈ turnLetters X ws letterCup tabTurns K.fillL 0 0 →
      K.turnMap X X' ws ws' letterCup letterCup' 0 0 0 x.1 m₀ = m →
      ∃ (x₀ : ℕ × ℕ) (s : List (FlowStep × Bool)) (v : ℕ) (xs a a' : Fin RT.letters)
        (is : Fin (RT.readerCount xs)), LetterChainOK ws passes K.fillL x₀ s x ∧ K.OffAt 0 x₀.1 ∧
        (x₀, v) ∈ varLetters K.fillL 0 0 ∧ sv m = K.varMap 0 0 0 x₀.1 v ∧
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
  obtain ⟨x₀, s, v, xs, a, a', is, hs, hx₀, hv, hsv, hk, hy, hsa, hf⟩ := hpub x m₀ hx hm₀ hmm.symm
  obtain ⟨s', h1, h2, -, h4⟩ := pubCoord_ctx hlo hM hcross hfree hseg htab hs hx₀ hx hv hm₀ hf
  refine ⟨_, _, s', xs, a, a', is, hsv ▸ h1, h2, hturn', hk, hy, hsa, h4, fun x'' h'' hc'' => ⟨[], ?_, rfl⟩⟩
  have hinj : ∀ e, ((K.offMap 0 0 x.1, x.2).1, e) ∈ leavesFrom K.fillR 0 →
      LeafTurnsInj (X := X') (ws := ws') (letterCup := letterCup') (tabTurns := tabTurns') e := by
    intro e he
    obtain ⟨hc1, hc2⟩ := leaf_not_comp K.fillR 0 _ he
    refine leafTurnsInj_of e hc1 hc2 fun l s t hel q q' hq hq' hqq => ?_
    subst hel
    have hL := leavesFrom_ctxR K 0 0 _ _ hx' he
    rw [htab _ l s t hL] at hq hq'
    exact hinjL _ l s t hL q q' hq hq' hqq
  exact (carrier_unique hlR hturn' h'' hcar hc'' hinj).symm

end Branch

end SymPlGH.Paper.Section14Record
