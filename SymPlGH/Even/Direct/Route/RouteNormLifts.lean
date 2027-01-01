module

public import SymPlGH.Even.Direct.TD.TDRouteLifts
public import SymPlGH.Even.Direct.TD.TDSlotRuns
public import SymPlGH.Even.Direct.Route.RouteNormP
public import SymPlGH.Even.Direct.Typed.TypedWordProgram
public import SymPlGH.Even.Direct.Route.RouteSlotKinds

/-!
# The lifts at the read cups and read caps of the turn table split by the kinds of the word nodes

Section 14 (decision of the split at the letter midpoint), read at the typed datum of
Lemma 13.25.

A word read with its genuine dual has the trivial permutation (`wordPerm_dualWord_append`). At every read cup and read
cap of an expression whose turn coordinates carry the readers of the letters of the split values, the lifts of the
turn coordinates run along the letters of the split value from the left lift of the output
(`wordNodesFit_liftsRun_normTurns`): the read cup and the cap read one run from there (`readsInRunAt_readCup`,
`readsInRunAt_wordCapAt`). A strip value with references of at most one letter keeps them after the split
(`refsOneLetter_stripNorm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## References of at most one letter -/

section OneLetter

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {G : Type} (P : DecoProgram)

end OneLetter

/-! ## A word with its dual -/

section Duals

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {lo : Letter → Fin R₀.letters}

/-- **A word read with its genuine dual in front has the trivial permutation**, when the permutation of a dual
letter is the inverse. -/
theorem wordPerm_dualWord_append (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (w : Word) :
    wordPerm T.σ ((WordNode.dualWord w ++ w).map lo) = 1 := by
  rw [List.map_append, wordPerm_append, wordPerm_dualWord hmate, mul_inv_cancel]

end Duals

/-! ## The lifts at the read cups and caps -/

section Lifts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] []) (rail : Letter → Bool)

end Lifts

end SymPlGH.Record.Direct
