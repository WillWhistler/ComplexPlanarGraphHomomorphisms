module

public import SymPlGH.Evaluation.Odd.Record.StrandTurnCoords
public import SymPlGH.Even.Direct.Typed.TypedWordProgram
public import SymPlGH.Even.Direct.TD.TDOracleMoved

/-!
# The caps and transports of a compressed expansion and their oracle words

See Section 14.

The input word of the expansion of a cap is the dual of its port word followed by the port word
(`expandVars_cap_input`), that of a table node its source port word (`expandVars_table_input`). Off the rails a cap
of an expansion with unread rail caps is a read cap, so it reads slots unless its port word is empty
(`capTurns_or_nil_of_off`). The letters of the genuine dual of the typed port word of a cap from its left lift
followed by that word are the typed word of the input word of the cap from its left lift (`capLetters_typed`). So the
oracle value of a read cap with the shape of its typed node, and the decorated input word of a transport with the
shape of its node, have the typed letters of the input word of the node from its left lift (`capOracle_letters`,
`trOracle_letters`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}

/-- **The input word of the expansion of a cap** is the dual of its port word followed by the port word. -/
theorem expandVars_cap_input (X : CompressedExpansion R.signature) (ws : WordProgram) (q : ℕ × Bool)
    {E : Σ u v, OExpr R.signature u v} {ps : List ℕ} (hE : CExpr.expandVars X ws (.cap q) = some (E, ps)) :
    E.1 = (WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf := by
  simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
  obtain ⟨e, -, rfl, -⟩ := hE
  rfl

/-- **The input word of the expansion of a table node** is its source port word. -/
theorem expandVars_table_input (X : CompressedExpansion R.signature) (ws : WordProgram) (l : ℕ) (s t : ℕ × Bool)
    {E : Σ u v, OExpr R.signature u v} {ps : List ℕ} (hE : CExpr.expandVars X ws (.table l s t) = some (E, ps)) :
    E.1 = (portWordAt ws s).map X.letterOf := by
  simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
  obtain ⟨e, -, rfl, -⟩ := hE
  rfl

/-- **A cap off the rails reads slots unless its port word is empty** (Lemmas 14.23 and 14.37): in an expansion with
unread rail caps whose letter caps read no slot, a cap whose port letters are off the rails is a read cap, whose turn
coordinates are the slots of its reader layer, empty exactly at the empty port word. -/
theorem capTurns_or_nil_of_off {X : CompressedExpansion R.signature}
    (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    {letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] []} {rail : Letter → Bool}
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w)) (hslot : ∀ a, readSlots (letterCap a) = [])
    (ws : WordProgram) (q : ℕ × Bool) (hoff : ∀ a ∈ portWordAt ws q, rail a = false) :
    turnCoords X letterCup ws (.cap q) ≠ [] ∨ portWordAt ws q = [] := by
  have hr : railWord rail (portWordAt ws q) = false := by
    cases h : portWordAt ws q with
    | nil => rfl
    | cons a w =>
        rw [h] at hoff
        unfold railWord
        simp [hoff a List.mem_cons_self]
  rw [turnCoords_cap_of (cap_eq_readCap_of hcapX hr), readSlots_readCap_of hslot]
  by_cases hn : portWordAt ws q = []
  · exact Or.inr hn
  · refine Or.inl fun h => hn ?_
    have h' := congrArg List.length h
    rw [List.length_map, length_readsSlots, List.length_map, List.length_append, length_dualWord] at h'
    exact List.eq_nil_of_length_eq_zero (by simpa using h')

/-- **The letters of the reader layer of a typed read cap are the typed word of its input word** (Lemma 13.25): the
genuine dual of the typed word of the port word `w` from its left lift at `ρ`, followed by that typed word, has as
datum
letters the typed word of the input word `wᵛ w` of the cap from its left lift at `ρ`. -/
theorem capLetters_typed {RT : RecordDatum L} {n : ℕ} {H : Type} [Group H] {T : LiftedLetters RT n H}
    {lo : Letter → Fin n} {tl : Letter → H → Letter} (lo' : Letter → Fin RT.letters)
    (hlo : ∀ x l, lo' (tl x l) = T.lo l (lo x)) (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (w : Word) (ρ : H) :
    (WordNode.dualWord (typedWordAt T lo tl w (leftLift T.σ (w.map lo) ρ)) ++
        typedWordAt T lo tl w (leftLift T.σ (w.map lo) ρ)).map lo' =
      T.word ((WordNode.dualWord w ++ w).map lo) (leftLift T.σ ((WordNode.dualWord w ++ w).map lo) ρ) := by
  have hp : wordPerm T.σ ((WordNode.dualWord w ++ w).map lo) = 1 := by
    rw [List.map_append, wordPerm_append, wordPerm_dualWord hmate, mul_inv_cancel]
  rw [dualWord_typedWordAt hmate hdual, List.map_append, map_typedWordAt T lo tl lo' hlo,
    map_typedWordAt T lo tl lo' hlo, List.map_append, LiftedLetters.word_append, wordPerm_dualWord hmate]
  have h1 : leftLift T.σ ((WordNode.dualWord w).map lo ++ w.map lo) ρ = ρ := by
    rw [← List.map_append, leftLift, hp, inv_one, one_mul]
  rw [h1, wordPerm_mul_leftLift]
  congr 1

section Oracle

variable {RT R₀ : RecordDatum L} {H : Type} [Group H] {T : LiftedLetters RT R₀.letters H}
  {lo₀ : Letter → Fin R₀.letters} {tl : Letter → H → Letter} {ws : WordProgram} {P : DecoProgram}
  {D : DecoReading RT} {trLabel : ℕ} {isStrip : ℕ → Bool} {Ir : ℕ → DecoSel RT RT.Perms}
  {X : CompressedExpansion R₀.signature}

/-- **The oracle value of a read cap with the shape of its typed node has the typed letters of its input word**
(Lemmas 14.24 and 14.34): a list of cap segments on the typed port word from its left lift. -/
theorem capOracle_letters (hlo : ∀ x l, D.lo (tl x l) = T.lo l (lo₀ x))
    (hmate : ∀ x, T.σ (lo₀ (dualLetter x)) = (T.σ (lo₀ x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo₀ x) * l) = dualLetter (tl x l)) (hX : X.letterOf = lo₀)
    {q : ℕ × Bool} {ρ : H} {off : ℕ} {σo : DecoSel RT RT.Perms}
    (hsh : OracleShapeT T lo₀ tl ws P trLabel isStrip Ir (.cap q) ρ off σo) {E : Σ u v, OExpr R₀.signature u v}
    {ps : List ℕ} (hE : CExpr.expandVars X ws (.cap q) = some (E, ps)) :
    SelWord.letters (DecoSel.den P D σo) = T.word E.1 (leftLift T.σ E.1 ρ) := by
  obtain ⟨ks, rfl, hw⟩ := hsh
  rw [expandVars_cap_input X ws q hE, hX, letters_den_capSegs, hw]
  exact capLetters_typed D.lo hlo hmate hdual _ ρ

/-- **The decorated input word of a transport with the shape of its node has the typed letters of its input word**
(Lemmas 14.24 and 14.34): a reference whose port word is the typed source port word from its left lift. -/
theorem trOracle_letters (hlo : ∀ x l, D.lo (tl x l) = T.lo l (lo₀ x)) (hX : X.letterOf = lo₀) {l : ℕ}
    {s t : ℕ × Bool} {ρ : H} {off : ℕ} {σo : DecoSel RT RT.Perms}
    (hsh : OracleShapeT T lo₀ tl ws P trLabel isStrip Ir (.table l s t) ρ off σo) (hl : l = trLabel)
    {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ} (hE : CExpr.expandVars X ws (.table l s t) = some (E, ps)) :
    SelWord.letters (DecoSel.den P D (Ir off)) = T.word E.1 (leftLift T.σ E.1 ρ) := by
  obtain ⟨-, h⟩ := hsh
  obtain ⟨i, g, fb, hI, hpw⟩ := h hl
  rw [hI, den_ref_letters, expandVars_table_input X ws l s t hE, hX]
  change (pw (eraseDecorated P) i (!fb)).map D.lo = _
  rw [hpw]
  exact map_typedWordAt T lo₀ tl D.lo hlo _ _

end Oracle

end SymPlGH.Record.Direct
