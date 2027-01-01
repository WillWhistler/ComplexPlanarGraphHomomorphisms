module

public import SymPlGH.Paper.Section14PlusDiscLetterMap

/-!
# The moves of an expression read off the labels of its own variables (Section 14.10, Lemma 14.47)

The moves of the input letters of an expression on their way down (`srcMoves`) and the moves carried by its composites
(`compMoves`) read the text tuple only at the variables of the expression: two tuples with the same labels there,
whatever the first variable of the expression in each, give the same moves (`srcMoves_seg`, `compMoves_seg`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

theorem seg_left {α : Type} (y y' : List α) (vb vb' m n : ℕ)
    (h : (y.drop vb).take (m + n) = (y'.drop vb').take (m + n)) : (y.drop vb).take m = (y'.drop vb').take m := by
  have := congrArg (List.take m) h
  simpa [List.take_take] using this

theorem seg_right {α : Type} (y y' : List α) (vb vb' m n : ℕ)
    (h : (y.drop vb).take (m + n) = (y'.drop vb').take (m + n)) :
    (y.drop (vb + m)).take n = (y'.drop (vb' + m)).take n := by
  have := congrArg (List.drop m) h
  simpa [List.drop_take, List.drop_drop, Nat.add_comm] using this

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **The moves of an input letter read the labels of the variables of the expression only.** -/
theorem srcMoves_seg : ∀ (c : CExpr R₀.signature) (ρ : H) (vb vb' : ℕ) (y y' : List (Fin d)) (j : ℕ),
    (y.drop vb).take (CExpr.varKinds c).length = (y'.drop vb').take (CExpr.varKinds c).length →
      srcMoves T code act inProgram outP X ws ρ c vb y j = srcMoves T code act inProgram outP X ws ρ c vb' y' j
  | .comp f g, ρ, vb, vb', y, y', j, h => by
      simp only [CExpr.varKinds, List.length_append] at h
      simp only [srcMoves]
      exact srcMoves_seg f ρ vb vb' y y' j (seg_left y y' vb vb' _ _ h)
  | .tensor f g, ρ, vb, vb', y, y', j, h => by
      simp only [CExpr.varKinds, List.length_append] at h
      have hl := seg_left y y' vb vb' _ _ h
      have hr := seg_right y y' vb vb' _ _ h
      simp only [srcMoves]
      split_ifs with hj
      · rw [show nVars f = (CExpr.varKinds f).length from rfl, show nVars g = (CExpr.varKinds g).length from rfl, hr,
          srcMoves_seg f _ vb vb' y y' j hl]
      · exact srcMoves_seg g ρ _ _ y y' _ hr
  | .occ _, _, _, _, _, _, _, _ => rfl
  | .read _, _, _, _, _, _, _, _ => rfl
  | .select _, _, _, _, _, _, _, _ => rfl
  | .identity _, _, _, _, _, _, _, _ => rfl
  | .cup _, _, _, _, _, _, _, _ => rfl
  | .cap _, _, _, _, _, _, _, _ => rfl
  | .table _ _ _, _, _, _, _, _, _, _ => rfl

/-- **The moves carried by the composites read the labels of the variables of the expression only.** -/
theorem compMoves_seg : ∀ (c : CExpr R₀.signature) (ρ : H) (vb vb' : ℕ) (y y' : List (Fin d)),
    (y.drop vb).take (CExpr.varKinds c).length = (y'.drop vb').take (CExpr.varKinds c).length →
      compMoves T code act inProgram outP X ws ρ c vb y = compMoves T code act inProgram outP X ws ρ c vb' y'
  | .comp f g, ρ, vb, vb', y, y', h => by
      simp only [CExpr.varKinds, List.length_append] at h
      have hl := seg_left y y' vb vb' _ _ h
      have hr := seg_right y y' vb vb' _ _ h
      simp only [compMoves]
      rw [compMoves_seg f ρ vb vb' y y' hl, compMoves_seg g ρ _ _ y y' hr]
      congr 1
      funext k
      exact srcMoves_seg T code act inProgram outP X ws g ρ _ _ y y' k hr
  | .tensor f g, ρ, vb, vb', y, y', h => by
      simp only [CExpr.varKinds, List.length_append] at h
      simp only [compMoves]
      rw [compMoves_seg f _ vb vb' y y' (seg_left y y' vb vb' _ _ h),
        compMoves_seg g ρ _ _ y y' (seg_right y y' vb vb' _ _ h)]
  | .occ _, _, _, _, _, _, _ => rfl
  | .read _, _, _, _, _, _, _ => rfl
  | .select _, _, _, _, _, _, _ => rfl
  | .identity _, _, _, _, _, _, _ => rfl
  | .cup _, _, _, _, _, _, _ => rfl
  | .cap _, _, _, _, _, _, _ => rfl
  | .table _ _ _, _, _, _, _, _, _ => rfl

end SymPlGH.Paper.Section14Record
