module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvChain
public import SymPlGH.Paper.Section14RecordMoveWBTermVacContentBeyond
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStepsRot
public import SymPlGH.Paper.Section14RecordRotSidesFaces

/-!
# The sides of the maps of the rotations at the unshaded bigon (Theorem 14.10 on records)

At the vacuum, the rotation of a content with its form by the letters of nonempty items `Y` (`vacRotStep`) writes the
dual chain of `Y` and turns across its last node, by the number of letters of `Y`, which is the length of the string of
that node; it keeps the sides of the maps of the rotations (`vacRotStep_rotSides`). At the merge, the rotation of a
content by the letters of a list of items in one rotation (`Record.rotBy`) turns across the node written for the dual
of their string, by the length of that string; it keeps the sides (`Record.rotBy_rotSides`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The rotation of the vacuum keeps the sides of the maps of the rotations** (Theorem 14.10 on records), when the
nodes of the items are nodes of the program with the strings they have in `r₀`; the program grows by appended
nodes. -/
theorem vacRotStep_rotSides (ops : KitFormOps K Kt letters bank Gen) (hinv : ops.rotInv = true) (r₀ : Record)
    (Y : List RItem) {rf : Record × BVForm} (h : rf.1.RotSides)
    (hYn : ∀ it ∈ Y, it.node < rf.1.program.length ∧ rf.1.program.word it.node = r₀.program.word it.node) :
    (vacRotStep ops r₀ Y rf).1.RotSides ∧ ∃ more, (vacRotStep ops r₀ Y rf).1.program = rf.1.program ++ more := by
  by_cases hY : Y = []
  · subst hY; exact ⟨h, [], by simp [vacRotStep]⟩
  rw [vacRotStep_eq ops r₀ hY rf]
  obtain ⟨hpl, hpw⟩ := word_dualChain r₀ Y rf.1.program hY hYn
  set ch := dualChain r₀ rf.1.program.length Y with hch
  have hs : (rf.1.vacPushWords ch.1).RotSides :=
    rotSides_extend h (more := ch.1) rfl (new := []) (by simp [Record.vacPushWords])
      fun idx _ _ _ _ he => by simp at he
  refine ⟨rotateNodes_rotSides ops hinv hs rf.2 _ _ (by simpa [Record.vacPushWords] using hpl) ?_, ch.1, ?_⟩
  · show ((rf.1.program ++ ch.1).word ch.2).length = _
    rw [hpw]; simp [WordNode.dualWord, itemsLetters']
  · show (Record.pushExprs _ _).program = _
    rw [Record.pushExprs_program]; rfl

/-- **The rotation of the merge keeps the sides of the maps of the rotations** (Theorem 14.10 on records), on a
program that refers backwards, when the nodes of the items are nodes of the program; the program grows by appended
nodes. -/
theorem Record.rotBy_rotSides (ops : KitFormOps K Kt letters bank Gen) (hinv : ops.rotInv = true) {r : Record}
    (hB : Backward r.program) (h : r.RotSides) (fi : ℕ) (l : List (ℕ × Bool))
    (hl : ∀ x ∈ l, x.1 < r.program.length) :
    (r.rotBy ops fi l).RotSides ∧ ∃ more, (r.rotBy ops fi l).program = r.program ++ more := by
  have hdl : ∀ x ∈ Record.dualPairs l, x.1 < r.program.length := fun x hx => by
    obtain ⟨y, hy, e⟩ := mem_dualPairs hx; rw [← e]; exact hl y hy
  obtain ⟨⟨more, hm⟩, -, hlt, hacc, -⟩ := pushAll_spec hB (Record.dualPairs l) hdl
  cases hpa : pushAll r.program (Record.dualPairs l) with
  | mk po ws =>
  rw [hpa] at hm hlt hacc
  simp only at hm hlt hacc
  cases po with
  | none =>
    have hrw : r.rotBy ops fi l = r := by unfold Record.rotBy; rw [hpa]
    rw [hrw]; exact ⟨h, [], by simp⟩
  | some p =>
    subst hm
    have hrw : r.rotBy ops fi l =
        ({ r with program := r.program ++ more } : Record).rotFace ops fi p (itemsString r.program l).length := by
      unfold Record.rotBy; rw [hpa]
    have hwp : (r.program ++ more).word p = WordNode.dualWord (itemsString r.program l) := by
      rw [show (r.program ++ more).word p = accWordS (r.program ++ more) (some p) from rfl, hacc,
        itemsString_dualPairs_mg]
    have hs : ({ r with program := r.program ++ more } : Record).RotSides :=
      rotSides_extend h (more := more) rfl (new := []) (by simp) fun idx _ _ _ _ he => by simp at he
    rw [hrw]
    refine ⟨Record.rotFace_rotSides ops hinv hs fi (hlt p rfl) ?_, more, ?_⟩
    · show ((r.program ++ more).word p).length = _
      rw [hwp, length_dualWord']
    · rw [Record.program_rotFace]

end SymPlGH.Paper.Section14Record
