module

public import SymPlGH.Even.Direct.LiftSelTypedProg
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkLiftOps

/-!
# The move programs of the annotated tokens

Lemma 14.37, at the lifts of the letters (Lemma 14.24). The walk at the lifts
  moves
the annotated tokens of its terms by a program of the label, the lift and the tokens (`ATokMoveP`): at the typed terms
the move at the running lifts (`moveATokSP`), in the relifting algebra that move followed by the retyping from the
  lift of
the move. The type carries the lifted letters and the readers of the walk.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (Tok)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {RT : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  [Fintype H]

/-- **A move program of the annotated tokens on an environment**: a program of the environment, the label, the lift
and the annotated tokens returning annotated tokens. -/
abbrev ATokMoveEP (_T : LiftedLetters RT n H) (readers : Fin n → ℕ)
    (_hreaders : ∀ l a, RT.readerCount (_T.lo l a) = readers a) (un : Fin RT.letters → Fin n)
    (_hun : ∀ x, RT.readerCount x = readers (un x)) (_act : H → RT.Perms → RT.Perms) {E : Type}
    (eE : BitEncoding E) : Type :=
  Program (E × (RT.Perms × (H × List (Tok RT × (H × H))))) (List (Tok RT × (H × H)))
    (prodBitEncoding eE (prodBitEncoding (EvenProg.permsBits (R := RT)) (prodBitEncoding (liftBits H)
      (aToksBits RT H)))) (aToksBits RT H)

end SymPlGH.Record.Direct
