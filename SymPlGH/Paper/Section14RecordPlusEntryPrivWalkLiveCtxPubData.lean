module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxPubStart

/-!
# The public data of the public turn coordinates of the private expression (Section 14.10, Lemma 14.47;
Lemma 14.37)

The public chain of a public coordinate starts at a reader of the public start variable, in a common subterm or inside a
hole of the context (`offAt_or_ctxHole`). When the private start variable of the mapped coordinate is the private copy
of the public one (`Record.privVarOf` of the sources), its value is the public value and its kind the public kind, the
private text tuple reads the public one at the private copies, and the sources name the variable of a reader of a common
subterm in the second filling and nowhere else (`privVarOf_eq_of_unique`), the public chains give the premise `hpub`
of `pubBranch_ctx_turnsInS` (`hpub_of_public`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section PubData

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {y y' : List (Fin d)} {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop}
  {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)} {K : SiteCtx R₀.signature} {ρ : H}

/-- **The public chains of the public coordinates give the premise `hpub`** of `pubBranch_ctx_turnsInS` (Lemma
14.47): a public coordinate `m₀` carried by a letter `x` of a common subterm is reached from a reader of its
public start variable `svP m₀` by a public chain whose move follows its public value `VP m₀`; when the mapped private
coordinate `m` has as start variable the private copy of `svP m₀`, as value `VP m₀` and the public kind, the private
text tuple reads the public one at the private copies, the sources name the variable of a reader of a common subterm in
the second filling and nowhere else, and every corresponding start of a reader inside a hole is a reader of the private
copy, the premise holds at `m`. -/
theorem hpub_of_public {kind kindP : ℕ → LabShape RT.letters} {ps psP : List ℕ} {sv svP : ℕ → ℕ}
    {V VP : ℕ → Equiv.Perm (Σ s, Fin (RT.slots s))} {srcs : List (Option ℕ)} (StartCorr : ℕ × ℕ → ℕ × ℕ → Prop)
    (m : ℕ)
    (hch : ∀ (x : ℕ × ℕ) (m₀ : ℕ), K.OffAt 0 x.1 → (x, m₀) ∈ turnLetters X ws letterCup tabTurns K.fillL 0 0 →
      K.turnMap X X' ws ws' letterCup letterCup' 0 0 0 x.1 m₀ = m →
      ∃ (x₀ : ℕ × ℕ) (s : List (FlowStep × Bool)) (xs a a' : Fin RT.letters) (is : Fin (RT.readerCount xs)),
        (x₀, svP m₀) ∈ varLetters K.fillL 0 0 ∧ LetterChainOK ws passes K.fillL x₀ s x ∧
        kindP (psP.getD (svP m₀) 0) = .reader xs ∧ (y[svP m₀]?).map Fin.val = some is.val ∧
        RT.letterSort a = RT.letterSort xs ∧
        Follows (chainTransport T code act (inPC T X ws) (outPC T X ws) X ws ρ K.fillL y s) (VP m₀) a a')
    (hcorr : ∀ (x : ℕ × ℕ) (m₀ : ℕ), K.OffAt 0 x.1 → (x, m₀) ∈ turnLetters X ws letterCup tabTurns K.fillL 0 0 →
      K.turnMap X X' ws ws' letterCup letterCup' 0 0 0 x.1 m₀ = m →
      sv m = Record.privVarOf srcs (svP m₀) ∧ V m = VP m₀ ∧
        kind (ps.getD (sv m) 0) = kindP (psP.getD (svP m₀) 0))
    (hy : ∀ (x₀ : ℕ × ℕ) (v : ℕ), (x₀, v) ∈ varLetters K.fillL 0 0 → y'[Record.privVarOf srcs v]? = y[v]?)
    (hsrc : ∀ (x₀ : ℕ × ℕ) (v : ℕ), (x₀, v) ∈ varLetters K.fillL 0 0 → K.OffAt 0 x₀.1 →
      srcs[K.varMap 0 0 0 x₀.1 v]? = some (some v) ∧ ∀ i, srcs[i]? = some (some v) → i = K.varMap 0 0 0 x₀.1 v)
    (hhole : ∀ (x₀ : ℕ × ℕ) (v : ℕ), (x₀, v) ∈ varLetters K.fillL 0 0 →
      ∀ (e e' : CExpr R₀.signature) (vbE vbE' : ℕ) (ρE : H) (oE oE' : ℕ),
      CtxHole T X ws K 0 0 ρ 0 0 e e' vbE vbE' ρE oE oE' → oE ≤ x₀.1 → x₀.1 < oE + leafCount e →
      ∀ u', StartCorr x₀ u' → (u', Record.privVarOf srcs v) ∈ varLetters K.fillR 0 0) :
    ∀ (x : ℕ × ℕ) (m₀ : ℕ), K.OffAt 0 x.1 → (x, m₀) ∈ turnLetters X ws letterCup tabTurns K.fillL 0 0 →
      K.turnMap X X' ws ws' letterCup letterCup' 0 0 0 x.1 m₀ = m →
      ∃ (x₀ : ℕ × ℕ) (s : List (FlowStep × Bool)) (v : ℕ) (xs a a' : Fin RT.letters)
        (is : Fin (RT.readerCount xs)), LetterChainOK ws passes K.fillL x₀ s x ∧
        ((K.OffAt 0 x₀.1 ∧ (x₀, v) ∈ varLetters K.fillL 0 0 ∧ sv m = K.varMap 0 0 0 x₀.1 v) ∨
          (∃ (e e' : CExpr R₀.signature) (vbE vbE' : ℕ) (ρE : H) (oE oE' : ℕ),
            CtxHole T X ws K 0 0 ρ 0 0 e e' vbE vbE' ρE oE oE' ∧ oE ≤ x₀.1 ∧ x₀.1 < oE + leafCount e ∧
            ∀ u', StartCorr x₀ u' → (u', sv m) ∈ varLetters K.fillR 0 0)) ∧
        kind (ps.getD (sv m) 0) = .reader xs ∧ (y'[sv m]?).map Fin.val = some is.val ∧
        RT.letterSort a = RT.letterSort xs ∧
        Follows (chainTransport T code act (inPC T X ws) (outPC T X ws) X ws ρ K.fillL y s) (V m) a a' := by
  intro x m₀ hx hm hmm
  obtain ⟨x₀, s, xs, a, a', is, hv, hs, hk, hyv, hsa, hf⟩ := hch x m₀ hx hm hmm
  obtain ⟨hsv, hV, hkind⟩ := hcorr x m₀ hx hm hmm
  have hb := varLetters_bounds_gen K.fillL 0 0 x₀ (svP m₀) hv
  refine ⟨x₀, s, svP m₀, xs, a, a', is, hs, ?_, by rw [hkind]; exact hk, by rw [hsv, hy x₀ _ hv]; exact hyv, hsa,
    by rw [hV]; exact hf⟩
  rcases offAt_or_ctxHole (T := T) (X := X) (ws := ws) K 0 0 ρ 0 0 x₀.1 (Nat.zero_le _) (by simpa using hb.2.1) with
    ho | ⟨e, e', vbE, vbE', ρE, oE, oE', hH, h1, h2⟩
  · obtain ⟨h1, h2⟩ := hsrc x₀ _ hv ho
    exact Or.inl ⟨ho, hv, by rw [hsv]; exact privVarOf_eq_of_unique h1 h2⟩
  · exact Or.inr ⟨e, e', vbE, vbE', ρE, oE, oE', hH, h1, h2, fun u' hu' => hsv ▸ hhole x₀ _ hv e e' vbE vbE' ρE oE oE'
      hH h1 h2 u' hu'⟩

end PubData

end SymPlGH.Paper.Section14Record
