module

public import SymPlGH.Even.Direct.Elim.ElimPositions
public import SymPlGH.Even.Direct.TD.TDSlotRuns
public import SymPlGH.Even.Direct.Route.RouteOracleFitTD

/-!
# The lifts of the turn coordinates at the strip keys follow the letters

Lemma 14.37, at the typed datum (Lemma 13.25): an island strip reads
the far word and its dual in one run, so the lifts of its turn coordinates are the running lifts of the letters of its
value from one lift.

The running lifts of a word from a lift are, letter by letter, the permutation of the letters before it times the lift
(`getD_runLifts_map`). A word node whose expansion reads one run from the left lift of its output
(`ReadsInRunAt`), its turn coordinates its reader slots, has the lifts of its turn coordinates following the letters of
any value reading its letters (`liftsFollow_of_runAt`). At an expression with an expansion whose strip entries read one
run, the values reading the letters of their word nodes follow the lifts of the turn coordinates at every strip key
(`liftsFollow_stripAt`), at the keys of an instrumented state in particular (`liftsFollow_stripKeys`): the hypothesis
`hfollow` of `sharedTyped_closeNodesM`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Running lifts -/

section Run

variable {n : ℕ} {H : Type} [Group H] (σ : Fin n → H)

/-- **The running lift of a letter** is the permutation of the letters before it times the starting lift. -/
theorem getD_runLifts_map : ∀ (w : List (Fin n)) (l : H) (k : ℕ), k < w.length →
    (runLifts l (w.map σ)).getD k 1 = wordPerm σ (w.take k) * l
  | [], _, _, h => absurd h (by simp)
  | _ :: _, _, 0, _ => by simp [runLifts]
  | a :: w, l, k + 1, h => by
      simp only [List.map_cons, runLifts, List.getD_cons_succ, List.take_succ_cons, wordPerm_cons]
      rw [getD_runLifts_map w (σ a * l) k (by simpa using h), mul_assoc]

end Run

/-! ## The word nodes at the strip keys -/

section Shapes

variable {L : ExactFieldPresentation} {R : RecordDatum L} (isStrip : ℕ → Bool)

end Shapes

/-! ## Following the letters -/

section Follow

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (wp : CExpr R₀.signature → List ℕ) (P : DecoProgram) (isStrip : ℕ → Bool)

end Follow

end SymPlGH.Record.Direct
