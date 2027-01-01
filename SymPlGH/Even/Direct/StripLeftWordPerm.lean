module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripKey
public import SymPlGH.Even.Direct.Typed.TypedWordTabs
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkLiftRecs
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalLifted

/-!
# The left outer identity of a word subdivision moves the lift over the letters of the key node

Lemmas 14.36 and 14.37 (the decoration clause at the left outer identity), read at the lifts
of the letters (Lemmas 14.24 and 14.37).

When the key node `n` of a word subdivision reads forward the letters of its left outer word `w₁`, the permutation of
the input of the identity of `w₁` is the permutation of the letters of `n` (`inPC_identity_nodeWord`), so the left lift
of that identity from a right lift `ρ` is the lift of the typed copy of `n` read at `ρ` in the orientation `true`
(`permLift_inPC_identity_nodeWord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Left

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (P : DecoProgram)

/-- **The input of the left outer identity has the permutation of the letters of the key node**
(Lemma 14.37): when the node `n` reads forward the letters of the word `w₁`. -/
theorem inPC_identity_nodeWord {n : ℕ} {w₁ : ℕ × Bool}
    (h : ((decoWordAt P n true).map Prod.fst).map X.letterOf =
      (portWordAt (eraseDecorated P) w₁).map X.letterOf) :
    EvenProg.inPC T X (eraseDecorated P) (.identity w₁) = wordPerm T.σ (tabNodeLetters X.letterOf P n) := by
  show wordPerm T.σ ((portWordAt (eraseDecorated P) w₁).map X.letterOf) = _
  rw [← h]
  rfl

/-- **The left lift of the left outer identity is the lift of the typed copy of the key node** in the orientation
`true` (Lemmas 14.24, 14.36 and 14.37): when the node `n` reads forward the letters of the word `w₁`. -/
theorem permLift_inPC_identity_nodeWord {n : ℕ} {w₁ : ℕ × Bool}
    (h : ((decoWordAt P n true).map Prod.fst).map X.letterOf =
      (portWordAt (eraseDecorated P) w₁).map X.letterOf) (ρ : H) :
    permLift (EvenProg.inPC T X (eraseDecorated P) (.identity w₁)) ρ = stripLift T X.letterOf P n true ρ := by
  rw [inPC_identity_nodeWord T X P h]
  rfl

end Left

end SymPlGH.Record.Direct
