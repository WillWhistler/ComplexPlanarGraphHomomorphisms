module

public import SymPlGH.Paper.Section14RecordMoveWLPEmissionRot
public import SymPlGH.Paper.Section14RecordRotSidesFaces

/-!
# The sides of the maps of the rotations at the unshaded doubled leaf (Lemma 14.9(a) on records)

The rotation of the node of a form by the letters of the items `l` (`wlpRotStep`) turns it across the new node of the
program for the dual of their string, by the number of their letters, which is the length of the string of that node;
it keeps the sides of the maps of the rotations (`wlpRotStep_rotSides`). In the residual configuration the move turns
contents only by this step, on the subdivided record, and by the rotation of the contraction that follows
(`m2RotStage_rotSides`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The rotation of the node of a form by the letters of items keeps the sides of the maps of the rotations**
(Lemma 14.9(a) on records), on a program that refers backwards, when the nodes of the items are nodes of the
program; the program grows by appended nodes. -/
theorem wlpRotStep_rotSides (ops : KitFormOps K Kt letters bank Gen) (hinv : ops.rotInv = true) {s : Record}
    (hB : Backward s.program) (h : s.RotSides) (fm : BVForm) (l : List (ℕ × Bool))
    (hl : ∀ x ∈ l, x.1 < s.program.length) :
    (wlpRotStep ops s fm l).1.RotSides ∧ ∃ more, (wlpRotStep ops s fm l).1.program = s.program ++ more := by
  cases l with
  | nil => exact ⟨h, [], by simp [wlpRotStep]⟩
  | cons y l =>
    obtain ⟨-, ⟨mo, hmo⟩, hp⟩ := wlpDualNode_spec hB (y :: l) (by simp) hl
    have hwp := wlpDualNode_word hB (y :: l) (by simp) hl
    have hs : ({ s with program := (wlpDualNode s.program (y :: l)).2 } : Record).RotSides :=
      rotSides_extend h (more := mo) hmo (new := []) (by simp) fun idx _ _ _ _ he => by simp at he
    refine ⟨rotateNodes_rotSides ops hinv hs fm _ _ hp (by
      show ((wlpDualNode s.program (y :: l)).2.word (wlpDualNode s.program (y :: l)).1).length = _
      rw [hwp, length_dualWord']), mo, ?_⟩
    show (Record.pushExprs _ _).program = _
    rw [Record.pushExprs_program]; exact hmo

end SymPlGH.Paper.Section14Record
