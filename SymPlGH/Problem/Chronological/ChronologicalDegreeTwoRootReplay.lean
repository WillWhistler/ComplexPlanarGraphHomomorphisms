module

public import SymPlGH.Problem.Fielded.FieldedChronologicalDegreeTwo
public import SymPlGH.Problem.Initial.InitialDegreeTwoRootRoster
public import SymPlGH.Problem.FramedCheckerboardReplayEntrance

/-!
# Replay the two opposite root contours at the printed contraction

Each live dart names its unique decorated root word. The two
surviving roots join their forward contour tails. The centre is
returned separately as the root of the forwarded host fringe.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.Permutation
open SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted

/-- Removing a selected original dart from its root leaves the
decorated contour in the actual forward rotation of that root. -/
def LiveRootContoursRead {n : ℕ} (rotation : Equiv.Perm (Fin n)) (original : Fin n → ℕ)
    (words : List (List DecoratedRootSlot)) : Prop :=
  ∀ d, ∃ before after : List DecoratedRootSlot,
    let mark : DecoratedRootSlot := (false,original d)
    words.filter (fun w => decide (mark ∈ w)) = [before ++ mark :: after] ∧ mark ∉ before ∧
    rootContourFlags (after ++ before) = ((orbitPortList rotation d).drop 1).map original

/-- The selected root contour is the row containing the mark. -/
theorem root_contour_selected {words : List (List DecoratedRootSlot)} {mark : DecoratedRootSlot}
    {row : List DecoratedRootSlot} (selected : words.filter (fun w => decide (mark ∈ w)) = [row]) :
    row ∈ words ∧ mark ∈ row ∧ ∀ w ∈ words, mark ∈ w → w = row := by
  have found : row ∈ words.filter (fun w => decide (mark ∈ w)) := by
    rw [selected]; exact List.mem_cons_self
  obtain ⟨member,atMark⟩ := List.mem_filter.mp found
  refine ⟨member,of_decide_eq_true atMark,?_⟩
  intro w member atMark
  have inFilter := List.mem_filter.mpr ⟨member,decide_eq_true atMark⟩
  change w ∈ words.filter (fun w => decide (mark ∈ w)) at inFilter
  rwa [selected,List.mem_singleton] at inFilter

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  degreeTwoStepRootRosterProgram degreeTwoStepRootCutsProgram degreeTwoStepAnchorProgram

end SymPlGH.Record
