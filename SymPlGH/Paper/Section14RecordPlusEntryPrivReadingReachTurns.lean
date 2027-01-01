module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingReach

/-!
# The letters carrying turn coordinates of a reached pair (Section 14.10; proof of Lemma 14.23)

Along two expressions read from their roots (`PairReach`), every letter of a reached arm carrying a turn coordinate,
at the turn slots and the leaves of the arm, carries it in the root (`PairReach.turnLetters_sub`), on both sides.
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
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {y t : List (Fin d)} {Site : CExpr R₀.signature → CExpr R₀.signature → Prop}

/-- **The letters of a reached pair carrying turn coordinates carry them in the roots**, at the turn slots and the
leaves of the pair, for any turn slots of the tables on either side. -/
theorem PairReach.turnLetters_sub (tabTurns tabTurns' : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))
    {c₀ c₀' : CExpr R₀.signature} {ρ₀ : H} {σ₀ : TSel R₀.readerCount}
    {c c' : CExpr R₀.signature} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
    (hr : PairReach T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t Site c₀ c₀' ρ₀ σ₀
      c c' vb vb' tb tb' ob ob' lo lo' ρ σ) :
    (∀ z k, (z, k) ∈ turnLetters X ws letterCup tabTurns c tb lo →
      (z, k) ∈ turnLetters X ws letterCup tabTurns c₀ 0 0) ∧
    (∀ z k, (z, k) ∈ turnLetters X' ws' letterCup' tabTurns' c' tb' lo' →
      (z, k) ∈ turnLetters X' ws' letterCup' tabTurns' c₀' 0 0) := by
  induction hr with
  | root => exact ⟨fun _ _ h => h, fun _ _ h => h⟩
  | compL _ _ _ ih =>
      exact ⟨fun z k h => ih.1 z k (List.mem_append_left _ h), fun z k h => ih.2 z k (List.mem_append_left _ h)⟩
  | compR _ _ _ ih =>
      exact ⟨fun z k h => ih.1 z k (List.mem_append_right _ h), fun z k h => ih.2 z k (List.mem_append_right _ h)⟩
  | tensorL _ _ _ ih =>
      exact ⟨fun z k h => ih.1 z k (List.mem_append_left _ h), fun z k h => ih.2 z k (List.mem_append_left _ h)⟩
  | tensorR _ _ _ ih =>
      exact ⟨fun z k h => ih.1 z k (List.mem_append_right _ h), fun z k h => ih.2 z k (List.mem_append_right _ h)⟩

end Reach

end SymPlGH.Paper.Section14Record
