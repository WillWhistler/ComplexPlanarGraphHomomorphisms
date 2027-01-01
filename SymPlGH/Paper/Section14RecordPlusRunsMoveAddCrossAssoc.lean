module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveAddCrossHeadGather
public import SymPlGH.Paper.Section14RecordPlusRunsMoveLocalAddComp

/-!
# Expressions with the same runs (Lemma 14.39(d): an addition)

Two expressions with the same leaves, the same source and target and the same joins (`ExprSame`) have the same
letters, runs, markers and occurrences; a map placed in one is placed in the other (`ExprSame.embed`). The two
bracketings of a composite of three are such (`exprSame_comp_assoc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData}

/-- **Two expressions with the same leaves, source, target and joins.** -/
structure ExprSame (W : WordProgram) (E E' : CExpr P.R.signature) : Prop where
  leaves : leavesFrom E 0 = leavesFrom E' 0
  count : leafCount E = leafCount E'
  src : runSrc W E 0 = runSrc W E' 0
  tgt : runTgt W E 0 = runTgt W E' 0
  joins : ∀ x y φ, RunJoins W E 0 x y φ ↔ RunJoins W E' 0 x y φ

namespace ExprSame

variable {W : WordProgram} {E E' : CExpr P.R.signature} (h : ExprSame W E E')
include h

theorem markers_same : markers E = markers E' := by unfold markers; rw [h.leaves]

theorem letterAt_iff (x : ℕ × ℕ) : LetterAt W E 0 x ↔ LetterAt W E' 0 x := by unfold LetterAt; rw [h.leaves]

theorem runLetter_iff (x : ℕ × ℕ) : RunLetter W E x ↔ RunLetter W E' x := by unfold RunLetter; rw [h.leaves]

theorem joinsAt_eq : JoinsAt W E 0 = JoinsAt W E' 0 := by
  funext x y; unfold JoinsAt; simp only [h.joins]

theorem linkedAt_eq : LinkedAt W E 0 = LinkedAt W E' 0 := by unfold LinkedAt; rw [h.joinsAt_eq]

theorem occLetter_same (Q p : ℕ) (x : ℕ × ℕ) : OccLetter W E Q p x ↔ OccLetter W E' Q p x := by
  unfold OccLetter; rw [h.leaves]

theorem occAt_iff (Q : ℕ) (B : OccBlock) : OccAt W E Q B ↔ OccAt W E' Q B := by unfold OccAt; rw [h.leaves]

/-- **A map placed in one of two expressions with the same runs is placed in the other.** -/
theorem embed {J : CExpr P.R.signature} {oJ : ℕ} (M : ExprEmbed W E' J oJ) : ExprEmbed W E J oJ where
  letter x hx hin := M.letter x ((h.runLetter_iff x).mp hx) hin
  letter' y hy := (h.runLetter_iff _).mpr (M.letter' y hy)
  joins x y φ hj := M.joins x y φ ((h.joins x y φ).mp hj)
  linked u v hl := by rw [h.linkedAt_eq]; exact M.linked u v hl
  marker e he hin := M.marker e (by rw [← h.markers_same]; exact he) hin
  marker' e he := by rw [h.markers_same]; exact M.marker' e he
  occ Q p x hx hin := M.occ Q p x ((h.occLetter_same Q p x).mp hx) hin
  src_in y b hy hin := M.src_in y b (by rw [← h.src]; exact hy) hin
  bound := by rw [h.count]; exact M.bound

end ExprSame

/-- **The two bracketings of a composite of three have the same runs.** -/
theorem exprSame_comp_assoc (W : WordProgram) (B T M : CExpr P.R.signature) :
    ExprSame W (.comp B (.comp T M)) (.comp (.comp B T) M) where
  leaves := leavesFrom_comp_assoc 0
  count := by simp [leafCount, Nat.add_assoc]
  src := rfl
  tgt := by simp [runTgt, leafCount, Nat.add_assoc]
  joins x y φ := runJoins_comp_assoc 0 x y φ

end SymPlGH.Paper.Section14Record
