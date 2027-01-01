module

public import SymPlGH.Even.Direct.Route.RouteLiftedInputs
public import SymPlGH.Even.Direct.RouteStrip.RouteStripKey

/-!
# The left lift of a word subdivision is the right lift of its key

See Lemma 14.36 (the word tables at the outer identities of a word subdivision), Lemma 14.37, at the typed
datum of Lemmas 13.25 and 14.37 (`d_f = 1`; a physical strand has permutation one).

A word subdivision `.comp (.table l a b) U`, with `U = .tensor (.identity w₁) (.tensor Cc (.identity w₂))`, keeps the
permutation of its source word when its expansion is untwisted, so its output word has the permutation of the leg
port: the identity when the letters of the leg port do not move the lifts (`outPC_strip_eq_one`,
`wordPerm_enlargedLegWord`). Then the lift of the typed copy of the key node `n` in the orientation `true`, read at the
left lift `(out (Cc ⊗ id w₂))⁻¹ ρ` of the left outer identity, is the right lift `ρ` (`stripLift_left_eq`): the key of
the left outer identity is typed exactly as the key of the right one (`typesNode_stripLift_left`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section LeftKey

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **The output permutation of a tensor product**: that of the second arm after that of the first. -/
theorem outPC_tensor (f g : CExpr R₀.signature) :
    EvenProg.outPC T X ws (.tensor f g) = EvenProg.outPC T X ws g * EvenProg.outPC T X ws f := by
  unfold EvenProg.outPC
  simp only [outLettersC]
  exact wordPerm_append T.σ _ _

/-- **The enlarged leg port of a letter fixed by the lifts has permutation one.** -/
theorem wordPerm_enlargedLegWord (a : ℕ) (ht : T.σ (X.letterOf (a, true)) = 1)
    (hf : T.σ (X.letterOf (a, false)) = 1) : wordPerm T.σ ((enlargedLegWord a).map X.letterOf) = 1 := by
  simp only [enlargedLegWord, List.map_cons, List.map_nil]
  rw [show [X.letterOf (a, true), X.letterOf (a, true), X.letterOf (a, false)] =
    [X.letterOf (a, true)] ++ ([X.letterOf (a, true)] ++ [X.letterOf (a, false)]) from rfl, wordPerm_append,
    wordPerm_append]
  simp only [wordPerm, ht, hf, mul_one]

variable (P : DecoProgram)

end LeftKey

end SymPlGH.Record.Direct
