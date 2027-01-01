module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveSpliceMain
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandChainValues
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandCoords
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxSlotFollowsFrame

/-!
# A public chain to a letter of a common subterm gives a private chain with share steps (Section 14.10,
Lemma 14.46; Lemma 14.37)

At a context matched along the public flow, a chain of letters from a reader of a variable of the first filling to a
letter of a common subterm, whose transport follows a permutation between typed letters of its ends, gives a chain with
share steps in the second filling, from a reader of the private variable to the mapped letter, whose transport follows
the same permutation (`pairChainS_of_public`): the chain splices along the context (`letterChain_splice`, from a reader
of a common subterm, or `letterChain_splice_start`, from a reader inside a hole), with the same transport.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Splice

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
  {sm : Fin R₀.letters → Bool} {tabTurns' : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
  {K : SiteCtx R₀.signature} {σ : TSel R₀.readerCount}

/-- **A public chain from a reader to a letter of a common subterm gives a private chain with share steps from a reader
of the private variable, with the same transport, following the same permutation.** -/
theorem pairChainS_of_public (hlo : X'.letterOf = X.letterOf)
    (hM : CtxMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' K
      0 0 0 0 1 σ)
    (hcross : ∀ (o : ℕ) (l : ℕ) (s t : ℕ × Bool) (j : ℕ), (o, CExpr.table l s t) ∈ leavesFrom K.fillL 0 →
      PortsEq ws ws' (CExpr.table l s t : CExpr R₀.signature) → passes l s t j →
      passes' l s t j ∧ tableCont ws' s (portWordAt ws' s).length j = tableCont ws s (portWordAt ws s).length j)
    (hfree : ∀ (z : ℕ × ℕ) (a : Fin R₀.letters), K.OffAt 0 z.1 → (z.1, CExpr.select [a]) ∈ freeSelects K.fillL 0 →
      (K.offMap 0 0 z.1, CExpr.select [a]) ∈ freeSelects K.fillR 0)
    (hseg : ∀ (e e' : CExpr R₀.signature) (vbE vbE' : ℕ) (ρE : H) (oE oE' : ℕ),
      CtxHole T X ws K 0 0 1 0 0 e e' vbE vbE' ρE oE oE' →
      ∀ (bu bv : Bool) (ju jv : ℕ) (u v u' v' : ℕ × ℕ) (s : List (FlowStep × Bool)),
        holeBnd ws e oE bu ju = some u → holeBnd ws e oE bv jv = some v →
        holeBnd ws' e' oE' bu ju = some u' → holeBnd ws' e' oE' bv jv = some v' →
        LetterChainIn (ws := ws) (passes := passes) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) K.fillL u s v →
        ∃ s', LetterChainS sm X' ws' letterCup' passes' tabTurns' K.fillR u' s' v' ∧
          (holeCorr T code act X' ws' ρE e' vbE' y' bv jv)⁻¹ *
              chainTransportS T code act (inPC T X' ws') (outPC T X' ws') X' ws' 1 K.fillR y' s' *
              holeCorr T code act X' ws' ρE e' vbE' y' bu ju =
            (holeCorr T code act X ws ρE e vbE y bv jv)⁻¹ *
              chainTransport T code act (inPC T X ws) (outPC T X ws) X ws 1 K.fillL y s *
              holeCorr T code act X ws ρE e vbE y bu ju)
    (StartCorr : ℕ × ℕ → ℕ × ℕ → Prop)
    (hsegS : ∀ (e e' : CExpr R₀.signature) (vbE vbE' : ℕ) (ρE : H) (oE oE' : ℕ),
      CtxHole T X ws K 0 0 1 0 0 e e' vbE vbE' ρE oE oE' →
      ∀ (u : ℕ × ℕ) (bv : Bool) (jv : ℕ) (v v' : ℕ × ℕ) (s : List (FlowStep × Bool)),
        oE ≤ u.1 → u.1 < oE + leafCount e → holeBnd ws e oE bv jv = some v → holeBnd ws' e' oE' bv jv = some v' →
        LetterChainIn (ws := ws) (passes := passes) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) K.fillL u s v →
        ∃ u' s', StartCorr u u' ∧ LetterChainS sm X' ws' letterCup' passes' tabTurns' K.fillR u' s' v' ∧
          (holeCorr T code act X' ws' ρE e' vbE' y' bv jv)⁻¹ *
              chainTransportS T code act (inPC T X' ws') (outPC T X' ws') X' ws' 1 K.fillR y' s' =
            (holeCorr T code act X ws ρE e vbE y bv jv)⁻¹ *
              chainTransport T code act (inPC T X ws) (outPC T X ws) X ws 1 K.fillL y s)
    {x₀ z : ℕ × ℕ} {v v' : ℕ} (hv : (x₀, v) ∈ varLetters K.fillL 0 0) (hz : K.OffAt 0 z.1)
    {Φ : Equiv.Perm (Σ s, Fin (RT.slots s))}
    (hch : PairChainOK T code act (inPC T X ws) (outPC T X ws) X ws passes 1 K.fillL y x₀ z Φ)
    (hvOff : K.OffAt 0 x₀.1 → ((K.offMap 0 0 x₀.1, x₀.2), v') ∈ varLetters K.fillR 0 0)
    (hvHole : ∀ (e e' : CExpr R₀.signature) (vbE vbE' : ℕ) (ρE : H) (oE oE' : ℕ),
      CtxHole T X ws K 0 0 1 0 0 e e' vbE vbE' ρE oE oE' → oE ≤ x₀.1 → x₀.1 < oE + leafCount e →
      ∀ u', StartCorr x₀ u' → (u', v') ∈ varLetters K.fillR 0 0)
    (hsort : ∀ (a : Fin RT.letters), LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 K.fillL 0 x₀ a →
      ∀ (u' : ℕ × ℕ) (a₁ : Fin RT.letters), (u', v') ∈ varLetters K.fillR 0 0 →
        LeafEntry T (inPC T X' ws') (outPC T X' ws') X' ws' 1 K.fillR 0 u' a₁ → RT.letterSort a₁ = RT.letterSort a) :
    ∃ x₀', (x₀', v') ∈ varLetters K.fillR 0 0 ∧
      PairChainS T code (act := act) X' ws' sm letterCup' passes' tabTurns' K.fillR y' x₀' (K.offMap 0 0 z.1, z.2) Φ := by
  obtain ⟨s, hs, a, a', ha, ha', hsl, hf⟩ := hch
  have hE : EndCorr T X ws ws' K 1 z (K.offMap 0 0 z.1, z.2) := Or.inl ⟨hz, rfl⟩
  have ha'R := leafEntry_ctx hlo hM hz ha'
  have hb := varLetters_bounds_gen K.fillL 0 0 x₀ v hv
  rcases offAt_or_ctxHole (T := T) (X := X) (ws := ws) K 0 0 1 0 0 x₀.1 (Nat.zero_le _) (by simpa using hb.2.1) with
    hx | ⟨e, e', vbE, vbE', ρE, oE, oE', hH, h1, h2⟩
  · obtain ⟨s', hs', ht⟩ := (letterChain_splice hlo hM hcross hfree hseg s.length s x₀ z _ le_rfl hs hE).1 hx
    have haR := leafEntry_ctx hlo hM hx ha
    refine ⟨_, hvOff hx, s', hs', a, a', haR, ha'R, hsl, ?_⟩
    rw [ht]
    exact hf
  · obtain ⟨u', s', hu', hs', ht⟩ :=
      letterChain_splice_start hlo hM hcross hfree hseg StartCorr hsegS hH x₀ ⟨h1, h2⟩ s z _ hs hE
    have hvu := hvHole e e' vbE vbE' ρE oE oE' hH h1 h2 u' hu'
    obtain ⟨a₁, ha₁⟩ := leafEntry_of_varLettersX T X' ws' K.fillR hvu
    have hs₁ := hsort a ha u' a₁ hvu ha₁
    refine ⟨u', hvu, s', hs', a₁, a', ha₁, ha'R, by rw [hs₁]; exact hsl, ?_⟩
    rw [ht]
    exact Follows.congr_sort hf hs₁.symm rfl

end Splice

end SymPlGH.Paper.Section14Record
