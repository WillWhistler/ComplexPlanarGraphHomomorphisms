module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapBand

/-!
# A band without occurrences carries the identity (Lemma 14.47)

In an expression without occurrences every band carries the identity permutation (`movesPerm_compMoves_occFree`); this
is used when a grouped cup is split into single-letter cups.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- Every band in an expression without occurrences carries the identity permutation. -/
theorem movesPerm_compMoves_occFree (hact : ∀ t, act t 1 = 1)
    (t : CExpr R₀.signature) (hfree : OccFree t = true)
    (l : H) (vb : ℕ) (y : List (Fin d)) (i k : ℕ) :
    movesPerm (((compMoves T code act inProgram outP X ws l t vb y).getD i fun _ => []) k) = 1 := by
  induction t generalizing l vb i with
  | comp f g ihf ihg =>
    simp only [OccFree, Bool.and_eq_true] at hfree
    cases i with
    | zero =>
      rw [compMoves, List.getD_cons_zero]
      exact movesPerm_srcMoves_occFree T code act inProgram outP X ws hact g hfree.2 l _ y k
    | succ i =>
      rw [compMoves, List.getD_cons_succ]
      by_cases h : i < (compMoves T code act inProgram outP X ws l f vb y).length
      · rw [List.getD_append _ _ _ _ h]
        exact ihf hfree.1 l vb i
      · rw [List.getD_append_right _ _ _ _ (Nat.le_of_not_lt h)]
        exact ihg hfree.2 l _ _
  | tensor f g ihf ihg =>
    simp only [OccFree, Bool.and_eq_true] at hfree
    rw [compMoves]
    by_cases h : i < (compMoves T code act inProgram outP X ws (permLift (outP g) l) f vb y).length
    · rw [List.getD_append _ _ _ _ h]
      exact ihf hfree.1 _ vb i
    · rw [List.getD_append_right _ _ _ _ (Nat.le_of_not_lt h)]
      exact ihg hfree.2 l _ _
  | _ => simp [compMoves, List.getD, movesPerm]


end SymPlGH.Paper.Section14Record
