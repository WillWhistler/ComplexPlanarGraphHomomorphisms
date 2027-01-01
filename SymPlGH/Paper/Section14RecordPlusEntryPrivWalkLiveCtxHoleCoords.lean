module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxTurns

/-!
# The turn coordinates of the second filling off the common subterms (Section 14.10, Lemma 14.47; Lemma 14.37)

A letter of the second filling of a context carrying a turn coordinate and lying in no common subterm lies in a hole of
the context, where it carries the same coordinate in the second site of the hole, numbered from the first coordinate
of the hole (`turnLetters_hole`), at a leaf of the site (`mem_turnLetters_leaf`) which is a leaf of the second
filling (`CtxHole.leaf_fillR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (X' : CompressedExpansion R₀.signature) (ws' : WordProgram)
  (letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)])
  (tabTurns' : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))

/-- **A letter of the second filling carrying a turn coordinate off the common subterms lies in a hole**, where it
carries the same coordinate in the second site, whose letters carry their coordinates in the second filling. -/
theorem turnLetters_hole : ∀ (K : SiteCtx R₀.signature) (vb vb' : ℕ) (ρ : H) (o o' tb : ℕ) (x : ℕ × ℕ) (m : ℕ),
    (x, m) ∈ turnLetters X' ws' letterCup' tabTurns' K.fillR tb o' → ¬ K.OffAtR o' x.1 →
    ∃ (e e' : CExpr R₀.signature) (vbE vbE' : ℕ) (ρE : H) (oE oE' tbE : ℕ),
      CtxHole T X ws K vb vb' ρ o o' e e' vbE vbE' ρE oE oE' ∧
        (x, m) ∈ turnLetters X' ws' letterCup' tabTurns' e' tbE oE' ∧
        ∀ y k, (y, k) ∈ turnLetters X' ws' letterCup' tabTurns' e' tbE oE' →
          (y, k) ∈ turnLetters X' ws' letterCup' tabTurns' K.fillR tb o'
  | .leaf c, _, _, _, _, o', tb, x, m, h, hn => by
      have hb := turnLetters_bounds_gen X' ws' letterCup' tabTurns' c tb o' x m h
      exact absurd ⟨hb.1, hb.2.1⟩ hn
  | .hole e e', vb, vb', ρ, o, o', tb, x, m, h, _ => ⟨e, e', vb, vb', ρ, o, o', tb, .here, h, fun _ _ hy => hy⟩
  | .comp f g, vb, vb', ρ, o, o', tb, x, m, h, hn => by
      simp only [SiteCtx.OffAtR, not_or] at hn
      rcases List.mem_append.mp h with h | h
      · obtain ⟨e, e', vbE, vbE', ρE, oE, oE', tbE, hH, hm, hs⟩ := turnLetters_hole f vb vb' ρ o o' tb x m h hn.1
        exact ⟨e, e', vbE, vbE', ρE, oE, oE', tbE, .compL hH, hm, fun y k hy => List.mem_append_left _ (hs y k hy)⟩
      · obtain ⟨e, e', vbE, vbE', ρE, oE, oE', tbE, hH, hm, hs⟩ := turnLetters_hole g _ _ ρ _ _ _ x m h hn.2
        exact ⟨e, e', vbE, vbE', ρE, oE, oE', tbE, .compR hH, hm, fun y k hy => List.mem_append_right _ (hs y k hy)⟩
  | .tensor f g, vb, vb', ρ, o, o', tb, x, m, h, hn => by
      simp only [SiteCtx.OffAtR, not_or] at hn
      rcases List.mem_append.mp h with h | h
      · obtain ⟨e, e', vbE, vbE', ρE, oE, oE', tbE, hH, hm, hs⟩ := turnLetters_hole f vb vb' _ o o' tb x m h hn.1
        exact ⟨e, e', vbE, vbE', ρE, oE, oE', tbE, .tensorL hH, hm, fun y k hy => List.mem_append_left _ (hs y k hy)⟩
      · obtain ⟨e, e', vbE, vbE', ρE, oE, oE', tbE, hH, hm, hs⟩ := turnLetters_hole g _ _ ρ _ _ _ x m h hn.2
        exact ⟨e, e', vbE, vbE', ρE, oE, oE', tbE, .tensorR hH, hm, fun y k hy => List.mem_append_right _ (hs y k hy)⟩

/-- **A letter carrying a turn coordinate carries it at its leaf**, whose letters carry their coordinates in the
expression. -/
theorem mem_turnLetters_leaf : ∀ (c : CExpr R₀.signature) (tb o : ℕ) (x : ℕ × ℕ) (m : ℕ),
    (x, m) ∈ turnLetters X' ws' letterCup' tabTurns' c tb o →
    ∃ (p : ℕ) (J : CExpr R₀.signature) (tb' : ℕ), (p, J) ∈ leavesFrom c o ∧ x.1 = p ∧
      (x, m) ∈ turnLetters X' ws' letterCup' tabTurns' J tb' p ∧
      ∀ y k, (y, k) ∈ turnLetters X' ws' letterCup' tabTurns' J tb' p →
        (y, k) ∈ turnLetters X' ws' letterCup' tabTurns' c tb o
  | .comp f g, tb, o, x, m, h => by
      rcases List.mem_append.mp h with h | h
      · obtain ⟨p, J, tb', hJ, hx, hm, hs⟩ := mem_turnLetters_leaf f tb o x m h
        exact ⟨p, J, tb', List.mem_append_left _ hJ, hx, hm, fun y k hy => List.mem_append_left _ (hs y k hy)⟩
      · obtain ⟨p, J, tb', hJ, hx, hm, hs⟩ := mem_turnLetters_leaf g _ _ x m h
        exact ⟨p, J, tb', List.mem_append_right _ hJ, hx, hm, fun y k hy => List.mem_append_right _ (hs y k hy)⟩
  | .tensor f g, tb, o, x, m, h => by
      rcases List.mem_append.mp h with h | h
      · obtain ⟨p, J, tb', hJ, hx, hm, hs⟩ := mem_turnLetters_leaf f tb o x m h
        exact ⟨p, J, tb', List.mem_append_left _ hJ, hx, hm, fun y k hy => List.mem_append_left _ (hs y k hy)⟩
      · obtain ⟨p, J, tb', hJ, hx, hm, hs⟩ := mem_turnLetters_leaf g _ _ x m h
        exact ⟨p, J, tb', List.mem_append_right _ hJ, hx, hm, fun y k hy => List.mem_append_right _ (hs y k hy)⟩
  | .cup q, tb, o, x, m, h => by
      have hb := turnLetters_bounds_gen X' ws' letterCup' tabTurns' (.cup q) tb o x m h
      simp only [leafCount] at hb
      exact ⟨o, .cup q, tb, by simp [leavesFrom], by omega, h, fun y k hy => hy⟩
  | .cap q, tb, o, x, m, h => by
      have hb := turnLetters_bounds_gen X' ws' letterCup' tabTurns' (.cap q) tb o x m h
      simp only [leafCount] at hb
      exact ⟨o, .cap q, tb, by simp [leavesFrom], by omega, h, fun y k hy => hy⟩
  | .table l s t, tb, o, x, m, h => by
      have hb := turnLetters_bounds_gen X' ws' letterCup' tabTurns' (.table l s t) tb o x m h
      simp only [leafCount] at hb
      exact ⟨o, .table l s t, tb, by simp [leavesFrom], by omega, h, fun y k hy => hy⟩
  | .occ _, _, _, _, _, h | .read _, _, _, _, _, h | .select _, _, _, _, _, h | .identity _, _, _, _, _, h => by
      simp [turnLetters] at h

variable {T X ws} in
/-- **The leaves of the second site of a hole are leaves of the second filling.** -/
theorem CtxHole.leaf_fillR {K : SiteCtx R₀.signature} {vb vb' : ℕ} {ρ : H} {o o' : ℕ} {e e' : CExpr R₀.signature}
    {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ} (h : CtxHole T X ws K vb vb' ρ o o' e e' vbE vbE' ρE oE oE') :
    ∀ {p : ℕ} {J : CExpr R₀.signature}, (p, J) ∈ leavesFrom e' oE' → (p, J) ∈ leavesFrom K.fillR o' := by
  induction h with
  | here => exact fun hJ => hJ
  | compL _ ih => exact fun hJ => List.mem_append_left _ (ih hJ)
  | compR _ ih => exact fun hJ => List.mem_append_right _ (ih hJ)
  | tensorL _ ih => exact fun hJ => List.mem_append_left _ (ih hJ)
  | tensorR _ ih => exact fun hJ => List.mem_append_right _ (ih hJ)

end SymPlGH.Paper.Section14Record
