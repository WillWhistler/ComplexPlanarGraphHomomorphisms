module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingTagSited
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtx

/-!
# A context around a reached pair (Section 14.10; proof of Lemma 14.23)

A pair of subterms reached from the roots along the public flow (`PairReach`) is a hole of a context of the two roots
whose holes are sites, at the same variables, right lift and leaves, as soon as the pair itself is a hole of a context
of the pair whose holes are sites (`PairReach.surround`): the context is built back up the path, completing every arm
off the path to a context of its related pair (`exists_siteCtx`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Reach

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {y y' t t' : List (Fin d)} {Site : CExpr R₀.signature → CExpr R₀.signature → Prop}


/-- **A context around a reached pair**: a hole of a context, whose holes are sites, of a pair reached from the roots
`c₀`, `c₀'` is a hole of a context of the roots whose holes are sites, at the same indices. -/
theorem PairReach.surround
    {c₀ c₀' c c' : CExpr R₀.signature} {ρ₀ ρ : H} {σ₀ σ : TSel R₀.readerCount}
    {vb vb' tb tb' ob ob' lo lo' : ℕ}
    (hr : PairReach T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t Site
      c₀ c₀' ρ₀ σ₀ c c' vb vb' tb tb' ob ob' lo lo' ρ σ)
    {d₁ d₂ : CExpr R₀.signature} {i i' p p' : ℕ} {τ : H} :
    ∀ K : SiteCtx R₀.signature, K.fillL = c → K.fillR = c' → K.HolesOK Site →
      CtxHole T X ws K vb vb' ρ lo lo' d₁ d₂ i i' τ p p' →
      ∃ G : SiteCtx R₀.signature, G.fillL = c₀ ∧ G.fillR = c₀' ∧ G.HolesOK Site ∧
        CtxHole T X ws G 0 0 ρ₀ 0 0 d₁ d₂ i i' τ p p' := by
  induction hr with
  | root => exact fun K hl hr hk hh => ⟨K, hl, hr, hk, hh⟩
  | compL _ _ hg ih =>
      rintro F rfl rfl hF hh
      obtain ⟨G, rfl, rfl, hG⟩ := exists_siteCtx hg
      exact ih (.comp F G) rfl rfl ⟨hF, hG⟩ (.compL hh)
  | compR _ hf _ ih =>
      rintro G rfl rfl hG hh
      obtain ⟨F, rfl, rfl, hF⟩ := exists_siteCtx hf
      exact ih (.comp F G) rfl rfl ⟨hF, hG⟩ (.compR hh)
  | tensorL _ _ hg ih =>
      rintro F rfl rfl hF hh
      obtain ⟨G, rfl, rfl, hG⟩ := exists_siteCtx hg
      exact ih (.tensor F G) rfl rfl ⟨hF, hG⟩ (.tensorL hh)
  | tensorR _ hf _ ih =>
      rintro G rfl rfl hG hh
      obtain ⟨F, rfl, rfl, hF⟩ := exists_siteCtx hf
      exact ih (.tensor F G) rfl rfl ⟨hF, hG⟩ (.tensorR hh)

end Reach

end SymPlGH.Paper.Section14Record
