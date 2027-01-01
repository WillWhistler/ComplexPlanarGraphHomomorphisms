module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxSiteMap

/-!
# The public turn coordinates of the second filling along chains (Section 14.10, Lemma 14.47; proof of
Lemma 14.23)

Along the public flow a context matches its two fillings. A turn coordinate of the first filling carried by a letter
of a common subterm, reached from the letter of a reader of a common subterm by a chain whose move follows a value,
gives the mapped turn coordinate of the second filling, carried by the mapped letter and reached from the mapped
reader of the mapped variable by a chain with share steps whose move follows the same value (`pubCoord_ctx`). Every
turn coordinate of the second filling carried by a letter of a common subterm is the mapped coordinate of one of the
first (`turnLetters_ctx_rev`), so the public coordinates of the second filling are reached in this way
(`pubCoord_ctx_rev`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section PubCoord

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

/-- **A public turn coordinate along a chain gives its mapped coordinate along a chain with share steps of the second
filling** (Lemma 14.47): a chain of the first filling from the reader `x₀` of the variable `v` to the letter `x`
carrying the turn coordinate `m`, both in common subterms, whose move follows `Φ`, gives a chain with share steps of
the second filling from the mapped reader of the mapped variable to the mapped letter carrying the mapped turn
coordinate, whose move follows `Φ`. -/
theorem pubCoord_ctx (hlo : X'.letterOf = X.letterOf)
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
    {x₀ x : ℕ × ℕ} {s : List (FlowStep × Bool)} {v m : ℕ}
    (hs : LetterChainOK ws passes K.fillL x₀ s x) (hx₀ : K.OffAt 0 x₀.1) (hx : K.OffAt 0 x.1)
    (hv : (x₀, v) ∈ varLetters K.fillL 0 0) (hturn : (x, m) ∈ turnLetters X ws letterCup tabTurns K.fillL 0 0)
    {Φ : Equiv.Perm (Σ s, Fin (RT.slots s))} {a a' : Fin RT.letters}
    (hf : Follows (chainTransport T code act (inPC T X ws) (outPC T X ws) X ws ρ K.fillL y s) Φ a a') :
    ∃ s', ((K.offMap 0 0 x₀.1, x₀.2), K.varMap 0 0 0 x₀.1 v) ∈ varLetters K.fillR 0 0 ∧
      LetterChainS sm X' ws' letterCup' passes' tabTurns' K.fillR (K.offMap 0 0 x₀.1, x₀.2) s'
        (K.offMap 0 0 x.1, x.2) ∧
      ((K.offMap 0 0 x.1, x.2), K.turnMap X X' ws ws' letterCup letterCup' 0 0 0 x.1 m) ∈
        turnLetters X' ws' letterCup' tabTurns' K.fillR 0 0 ∧
      Follows (chainTransportS T code act (inPC T X' ws') (outPC T X' ws') X' ws' ρ K.fillR y' s') Φ a a' := by
  obtain ⟨s', hs', hf'⟩ := letterChain_follows hlo hM hcross hfree hseg hs hx₀ (Or.inl ⟨hx, rfl⟩) hf
  exact ⟨s', varLetters_ctx K 0 0 0 0 x₀ v hx₀ hv, hs',
    turnLetters_ctx K 0 0 0 0 (leavesOK_of_ctxMatch hM) htab x m hx hturn, hf'⟩

/-- **A turn coordinate of the second filling carried by a letter of a common subterm is reached along a chain with
share steps from the public chains** (Lemma 14.47): the letter and the coordinate are the mapped letter and the
mapped coordinate of a letter of the first filling carrying a turn coordinate (`turnLetters_ctx_rev`), and when that
coordinate is reached from a reader of a common subterm by a chain whose move follows `Φ`, the coordinate of the second
filling is reached from the mapped reader of the mapped variable by a chain with share steps whose move follows `Φ`
(`pubCoord_ctx`). -/
theorem pubCoord_ctx_rev (hlo : X'.letterOf = X.letterOf)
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
    {x' : ℕ × ℕ} {m' : ℕ} (hx' : K.OffAtR 0 x'.1)
    (hturn' : (x', m') ∈ turnLetters X' ws' letterCup' tabTurns' K.fillR 0 0)
    (hpub : ∀ (x : ℕ × ℕ) (m : ℕ), K.OffAt 0 x.1 → (x, m) ∈ turnLetters X ws letterCup tabTurns K.fillL 0 0 →
      ∃ (x₀ : ℕ × ℕ) (s : List (FlowStep × Bool)) (v : ℕ) (Φ : Equiv.Perm (Σ s, Fin (RT.slots s)))
        (a a' : Fin RT.letters), LetterChainOK ws passes K.fillL x₀ s x ∧ K.OffAt 0 x₀.1 ∧
        (x₀, v) ∈ varLetters K.fillL 0 0 ∧
        Follows (chainTransport T code act (inPC T X ws) (outPC T X ws) X ws ρ K.fillL y s) Φ a a') :
    ∃ (x : ℕ × ℕ) (m : ℕ) (x₀ : ℕ × ℕ) (v : ℕ) (Φ : Equiv.Perm (Σ s, Fin (RT.slots s))) (a a' : Fin RT.letters)
      (s' : List (Option FlowStep × Bool)), x' = (K.offMap 0 0 x.1, x.2) ∧
      m' = K.turnMap X X' ws ws' letterCup letterCup' 0 0 0 x.1 m ∧
      (x, m) ∈ turnLetters X ws letterCup tabTurns K.fillL 0 0 ∧
      ((K.offMap 0 0 x₀.1, x₀.2), K.varMap 0 0 0 x₀.1 v) ∈ varLetters K.fillR 0 0 ∧
      LetterChainS sm X' ws' letterCup' passes' tabTurns' K.fillR (K.offMap 0 0 x₀.1, x₀.2) s' x' ∧
      Follows (chainTransportS T code act (inPC T X' ws') (outPC T X' ws') X' ws' ρ K.fillR y' s') Φ a a' := by
  obtain ⟨x, m, hx, hm, rfl, rfl⟩ := turnLetters_ctx_rev K 0 0 0 0 (leavesOK_of_ctxMatch hM) htab x' m' hx' hturn'
  obtain ⟨x₀, s, v, Φ, a, a', hs, hx₀, hv, hf⟩ := hpub x m hx hm
  obtain ⟨s', h1, h2, -, h4⟩ := pubCoord_ctx hlo hM hcross hfree hseg htab hs hx₀ hx hv hm hf
  exact ⟨x, m, x₀, v, Φ, a, a', s', rfl, rfl, hm, h1, h2, h4⟩

end PubCoord

end SymPlGH.Paper.Section14Record
