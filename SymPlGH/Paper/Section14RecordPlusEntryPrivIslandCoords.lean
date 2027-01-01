module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandWalk
public import SymPlGH.Paper.Section14RecordPlusEntryValuesTurns

/-!
# A letter reached by the search follows the value of its chain (Section 14.10, Lemma 14.47; Lemma 14.37)

A letter of a reader of a text variable has a typed letter (`leafEntry_of_varLettersX`). So when the search for the
start of a letter succeeds (`startWalk`), the letter is reached from the start found, which carries the variable
`walkStartVar`, along a chain of letters with share steps whose transport follows the value of the chain found
(`chainStepsVal` of `walkChain`, `startWalk_follows`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **A letter of a reader of a text variable has a typed letter.** -/
theorem leafEntry_of_varLettersX (c : CExpr R₀.signature) {x : ℕ × ℕ} {v : ℕ} (h : (x, v) ∈ varLetters c 0 0) :
    ∃ a, LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x a := by
  have hmem : ∀ {ℓ : CExpr R₀.signature}, (x.1, ℓ) ∈ leavesFrom c 0 →
      ∃ ρo, (x.1, ℓ, ρo) ∈ leafInfo (outP := outPC T X ws) 1 c 0 := by
    intro ℓ hl
    rw [leavesFrom_eq_leafInfo (outP := outPC T X ws) 1 c 0] at hl
    obtain ⟨⟨o', ℓ', ρo⟩, he, he'⟩ := List.mem_map.mp hl
    simp only [Prod.mk.injEq] at he'
    obtain ⟨rfl, rfl⟩ := he'
    exact ⟨ρo, he⟩
  rcases varLetters_leaf _ 0 0 x v h with ⟨a, hl, h2⟩ | ⟨ls, j, hl, hj, h2⟩
  · obtain ⟨ρo, he⟩ := hmem hl
    have hw := getElem?_word (T := T) (outLettersC X ws (CExpr.read a))
      (permLift (outPC T X ws (CExpr.read a)) ρo) 0
    have hjl : (outLettersC X ws (CExpr.read a))[0]? = some a := rfl
    rw [hjl] at hw
    refine ⟨_, _, he, 0, Or.inr ⟨?_, hw⟩⟩
    obtain ⟨x1, x2⟩ := x
    simp only at h2
    subst h2
    rfl
  · obtain ⟨ρo, he⟩ := hmem hl
    have hw := getElem?_word (T := T) (outLettersC X ws (CExpr.select ls))
      (permLift (outPC T X ws (CExpr.select ls)) ρo) j
    have hjl : (outLettersC X ws (CExpr.select ls))[j]? = some ls[j] :=
      List.getElem?_eq_getElem hj
    rw [hjl] at hw
    refine ⟨_, _, he, j, Or.inr ⟨?_, hw⟩⟩
    obtain ⟨x1, x2⟩ := x
    simp only at h2
    subst h2
    simp [runTgt, hj]

variable (sm : Fin R₀.letters → Bool)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (pass : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Bool) (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))

/-- **A letter reached by the search follows the value of its chain** (Lemma 14.47): when the search from the
letter `x` returns `ls`, the start `walkEnd x ls` carries the variable `walkStartVar`, and a chain of letters with
share steps from it to `x` has a transport following the list of the value `chainStepsVal` of the chain found, from a
typed letter of the start; when the crossings pass equal letters and the share steps join letters of one sort. -/
theorem startWalk_follows [RT.PrincipalReaders] (c : CExpr R₀.signature) (htyp : LetTyped X ws c)
    (hσ : ∀ x, T.σ (X.letterOf (dualLetter x)) * T.σ (X.letterOf x) = 1)
    (hdualL : ∀ (l : H) (x : Letter),
      T.lo (T.σ (X.letterOf x) * l) (X.letterOf (dualLetter x)) = RT.dual (T.lo l (X.letterOf x)))
    (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
    (hcross : ∀ o l s t j, (o, CExpr.table l s t) ∈ leavesFrom c 0 → j < (portWordAt ws t).length →
      pass l s t j = true → tableCont ws s (portWordAt ws s).length j < (portWordAt ws s).length ∧
        (portWordAt ws t)[j]? = (portWordAt ws s)[tableCont ws s (portWordAt ws s).length j]?)
    (hshare : ∀ x x', ShareJoins sm X ws letterCup tabTurns c x x' → ∀ a,
      LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x a →
        ∃ a', LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 x' a' ∧ RT.letterSort a' = RT.letterSort a)
    (y : List (Fin d)) {x : ℕ × ℕ} {ls : List ((ℕ × ℕ) × (Option FlowStep × Bool))}
    (hw : startWalk X ws sm letterCup pass tabTurns c x = some ls) :
    (walkEnd x ls, walkStartVar c x ls) ∈ varLetters c 0 0 ∧
      ∃ (s : List (Option FlowStep × Bool)) (a a' : Fin RT.letters),
        LetterChainS sm X ws letterCup (fun l s t j => pass l s t j = true) tabTurns c (walkEnd x ls) s x ∧
        LeafEntry T (inPC T X ws) (outPC T X ws) X ws 1 c 0 (walkEnd x ls) a ∧
        Follows (chainTransportS T code act (inPC T X ws) (outPC T X ws) X ws 1 c y s)
          (listHom hτ.act hτ.mul (chainStepsVal T hτ code X ws c y (walkChain ls))) a a' := by
  obtain ⟨hv, hch⟩ := startWalk_sound X ws sm letterCup pass tabTurns hw
  refine ⟨hv, ?_⟩
  obtain ⟨s, hs, a, a', ha, -, -, hf⟩ := pairChainS_steps hτ (sm := sm) (letterCup := letterCup) (tabTurns := tabTurns)
    (code := code) c htyp hσ hdualL hds hcross hshare y (walkChain ls) _ x hch
    (leafEntry_of_varLettersX T X ws c hv)
  exact ⟨s, a, a', hs, ha, hf⟩

end SymPlGH.Paper.Section14Record
