module

public import SymPlGH.Even.Direct.LetterFitCompact
public import SymPlGH.Even.Direct.LetterFitNodes
public import SymPlGH.Even.Direct.Route.RouteSlotKinds

/-!
# The letter fit of the compact oracle

Lemmas 14.34 and 14.37: the untyped
letter fit behind the kinds of the turn slots of the typed oracle.

The turn coordinates of a word node are the reader slots of its expansion (`turnCoords_eq_readSlots`), and the reader
slots carry the readers of the read letters (`kindIdx_readSlots`); so a word node whose value carries the letters read
by its expansion has the readers of the letters of its value at its turn coordinates (`nodeLetterFit_of_lettersRead`).
At the compact oracle of an output keeping the letters of the instrumented elimination of a state, every word node of
the compiled expression does (`wordNodesFit_compact`), when the nodes of the state carry their letters
(`wordNodesFit_compact_of_nodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The turn coordinates at the readers of the read letters -/

section Bridge

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {X : CompressedExpansion R₀.signature} {ws : WordProgram} {P : DecoProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}

/-- **The turn coordinates of a word node are the reader slots of its expansion**, the cups of the expansion being the
read cups of letter cups that read no slot. -/
theorem turnCoords_eq_readSlots (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcup_r : ∀ a, readSlots (letterCup a) = []) :
    ∀ (J : CExpr R₀.signature), IsWordNode J → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws J = some (E, ps) → turnCoords X letterCup ws J = readSlots E.2.2
  | .table l s t, _, E, ps, hE => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
      obtain ⟨e, he, rfl, -⟩ := hE
      simp only [turnCoords, he]
  | .identity q, _, E, ps, hE => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, -⟩ := hE
      rfl
  | .cup q, _, E, ps, hE => by
      simp only [CExpr.expandVars, hcupX, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, -⟩ := hE
      change _ = (readSlots (wordCup X.letterOf letterCup (portWordAt ws q))).map (· + 1) ++ _
      rw [readSlots_wordCup_of hcup_r, readSlots_readsOn]
      rfl
  | .cap q, _, E, ps, hE => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
      obtain ⟨e, he, rfl, -⟩ := hE
      exact turnCoords_cap_of he
  | .comp _ _, h, _, _, _ => h.elim
  | .tensor _ _, h, _, _, _ => h.elim
  | .occ _, h, _, _, _ => h.elim
  | .read _, h, _, _, _ => h.elim
  | .select _, h, _, _, _ => h.elim

/-- **A word node whose value carries the letters read by its expansion has, at its turn coordinates, the readers of
the letters of its value** (the untyped letter fit, Lemma 14.37). -/
theorem nodeLetterFit_of_lettersRead (turns : List (ℕ × DecoSel R₀ ℕ)) (J : CExpr R₀.signature) (off : ℕ)
    (hwp : ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars X ws J = some (E, ps) →
      turnCoords X letterCup ws J = readSlots E.2.2)
    (h : LettersRead X ws P J ((turns.lookup off).getD (.lit []))) :
    NodeLetterFit X ws (turnCoords X letterCup ws) turns P J off := by
  intro E ps hE
  rw [hwp hE, h E ps hE]
  exact kindIdx_readSlots E.2.2

/-- **The letters read at every word node give the letter fit at every word node**, read at any right lift. -/
theorem wordNodesFit_of_lettersAt (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcup_r : ∀ a, readSlots (letterCup a) = []) (turns : List (ℕ × DecoSel R₀ ℕ)) :
    ∀ (c : CExpr R₀.signature) (ρ : H) (off : ℕ),
      LettersReadAt X ws P (fun k => (turns.lookup k).getD (.lit [])) c off →
      WordNodesFit T X ws (fun _ J off => NodeLetterFit X ws (turnCoords X letterCup ws) turns P J off) ρ c off
  | .comp f g, ρ, off, h => ⟨wordNodesFit_of_lettersAt hcupX hcup_r turns f ρ off h.1,
      wordNodesFit_of_lettersAt hcupX hcup_r turns g ρ _ h.2⟩
  | .tensor f g, ρ, off, h => ⟨wordNodesFit_of_lettersAt hcupX hcup_r turns f _ off h.1,
      wordNodesFit_of_lettersAt hcupX hcup_r turns g ρ _ h.2⟩
  | .table l s t, _, off, h =>
      nodeLetterFit_of_lettersRead turns (.table l s t) off
        (turnCoords_eq_readSlots hcupX hcup_r (.table l s t) trivial) h
  | .identity q, _, off, h =>
      nodeLetterFit_of_lettersRead turns (.identity q) off
        (turnCoords_eq_readSlots hcupX hcup_r (.identity q) trivial) h
  | .cup q, _, off, h =>
      nodeLetterFit_of_lettersRead turns (.cup q) off
        (turnCoords_eq_readSlots hcupX hcup_r (.cup q) trivial) h
  | .cap q, _, off, h =>
      nodeLetterFit_of_lettersRead turns (.cap q) off
        (turnCoords_eq_readSlots hcupX hcup_r (.cap q) trivial) h
  | .occ _, _, _, _ => trivial
  | .read _, _, _, _ => trivial
  | .select _, _, _, _ => trivial

end Bridge

/-! ## The compiled expression of a state -/

section State

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R₀.signature) (NT : NodeTables R₀.signature) (Tb : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr R₀.signature)
  (segsOf : MacroState → ℕ → List (ℕ × Bool)) (entOf : MacroState → ℕ × Bool → List Bool)
  (nodePorts : MacroState → MacroVertex → List (List AccTerm))
  (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel R₀ AccTerm))
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])

end State

end SymPlGH.Record.Direct
