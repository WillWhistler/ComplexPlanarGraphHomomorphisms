module

public import SymPlGH.Problem.Chronological.ChronologicalBigonCut
public import SymPlGH.Problem.Chronological.ChronologicalFoldedWhiteLeaf
public import SymPlGH.Problem.Fielded.FieldedChronologicalDegreeTwo

/-!
# The last chronological row is the folded white leaf

The degree-two and both bigon edits leave a live rooted core.
The protected black exterior keeps the base of a black leaf.
Thus the last row takes the two-corner host closure.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.PermutationSystem
open SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

abbrev Input_checkerboardLastWhiteLeaf := FieldedEvenEdgefulInput R
abbrev CheckerboardLastWhiteLeaf.source (x : Input_checkerboardLastWhiteLeaf R) := publicBlockFaceMap x.val.val.graph
open CheckerboardLastWhiteLeaf
abbrev CheckerboardLastWhiteLeaf.trace (x : Input_checkerboardLastWhiteLeaf R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

/-- The printed tag of the final row selects the actual folded
white petal. Its local two-corner closure supplies the terminal
component for the native record. -/
theorem fieldedEvenCheckerboardTraceProgram_last_is_foldedWhiteLeaf (x : Input_checkerboardLastWhiteLeaf R)
    (plane : (source R x).IsPlane) (clock : ℕ) (active : clock < (trace R x).length)
    (C : FieldedCheckerboardCutRead (source R x) plane.1 ((trace R x).get ⟨clock,active⟩))
    (last : clock+1 = (trace R x).length) : C.physicalTag = 4 := by
  let row := (trace R x).get ⟨clock,active⟩
  have noLater : ¬clock+1 < (trace R x).length := Nat.not_lt_of_ge last.ge
  have empty : row.2.2.1.2.1.1.length = 0 := by
    rcases fieldedEvenCheckerboardTraceProgram_after R x plane clock active with ⟨later,_,_⟩ | ⟨_,_,done⟩
    · exact (noLater later).elim
    · exact congrArg (fun data : NumericDegreeTwoUpdate => data.2.1.1.length) done
  have which : C.physicalTag = 0 ∨ C.physicalTag = 1 ∨ C.physicalTag = 2 ∨ C.physicalTag = 3 ∨ C.physicalTag = 4 := by
    generalize C.physicalTag = k
    fin_cases k <;> decide
  rcases which with two | bigon | leaf | bigon | white
  · obtain ⟨_, _, _, _, _, _, _, later, _⟩ := fieldedEvenCheckerboardTraceProgram_degreeTwoPlacement R x plane clock
      active C two
    exact (noLater later).elim
  · exact (Nat.ne_of_gt (C.bigon_has_successor_flag (Or.inl bigon)) empty).elim
  · obtain ⟨_,_,_,later,_⟩ := fieldedEvenCheckerboardTraceProgram_blackLeafOneRoot R x plane clock active C leaf
    exact (noLater later).elim
  · exact (Nat.ne_of_gt (C.bigon_has_successor_flag (Or.inr bigon)) empty).elim
  · exact white

/-- At the last clock the two closed host sockets have distinct
original addresses on opposite original shores. The exit is
exactly the protected base, with the terminal bit on that row. -/
theorem fieldedEvenCheckerboardTraceProgram_terminalHostSlots_withShore (x : Input_checkerboardLastWhiteLeaf R)
    (plane : (source R x).IsPlane) (clock : ℕ) (active : clock < (trace R x).length)
    (C : FieldedCheckerboardCutRead (source R x) plane.1 ((trace R x).get ⟨clock,active⟩))
    (last : clock+1 = (trace R x).length) :
    let row := (trace R x).get ⟨clock,active⟩
    ∃ tip : Fin C.current.dartCount, C.origin tip ≠ C.origin C.root ∧
      foldedWhiteStepSlotsProgram.run row = ((C.origin C.root).val,(C.origin tip).val,(C.origin C.root).val,true) ∧
      shoreSide (publicBlockFaceHost x.val.val.graph (C.origin tip)) =
        !(shoreSide (publicBlockFaceHost x.val.val.graph (C.origin C.root))) ∧
      row.2.2.1 = ([],(([],[]),0)) := by
  intro row
  have tag := fieldedEvenCheckerboardTraceProgram_last_is_foldedWhiteLeaf R x plane clock active C last
  obtain ⟨M,colour,root,_,_,printed,next⟩ :=
    fieldedEvenCheckerboardTraceProgram_foldedWhiteLeafSlots R x plane clock active C tag
  rcases next with ⟨_,_,_,_,later,_⟩ | ⟨empty,cycle,_,_,_,finished⟩
  · exact (Nat.not_lt_of_ge last.ge later).elim
  have fixed : M.afterDisk.left M.attachment = M.attachment := by
    by_contra moved
    exact empty.false (M.afterRoot moved)
  have planar := C.current.componentPermutationSystem_planarEulerMeasure_zero C.plane.1
    ((C.current.isPlanar_iff_isPlane_of_connected C.plane.2.2.1 C.plane.2.1).mpr C.plane)
  have connected := (C.current.componentPermutationSystem_componentCount C.plane.1).trans
    (C.current.componentCount_eq_one_of_connected C.plane.2.2.1 C.plane.2.1)
  have outside := fieldedEvenCheckerboardTraceProgram_blackRoot R x plane clock active C
  have blackRoot : M.colouring.faceColour M.root = true := by rwa [colour,root]
  have base := (M.foldedLeaf_terminal_of_blackRoot planar connected blackRoot fixed).1
  have mark : M.firstMate = C.root := base.symm.trans root
  have distinct : C.origin M.nextDart ≠ C.origin C.root := by
    rw [← mark]
    exact fun same => M.firstMate_ne_next (C.forest.contours.injective same).symm
  refine ⟨M.nextDart,distinct,?_,?_,finished⟩
  · change foldedWhiteStepSlotsProgram.run row = _ at printed
    rw [printed,cycle.second_to_first,mark,decide_eq_true fixed]
  · have before := (fieldedEvenCheckerboardTraceProgram_prefixes R x plane clock active).1
    change row.1.1 = fieldedEvenCheckerboardSchedulePrefix R x (List.replicate clock ()) at before
    have rows : (fieldedEvenCheckerboardSchedulePrefix R x (List.replicate clock ())).1.2.1 =
        C.current.checkerboardMoveRows := by
      rw [← before]
      exact C.rows
    obtain ⟨present,inherits⟩ := fieldedEvenCheckerboardSchedulePrefix_read_colours R x plane
      (List.replicate clock ()) C.plane C.origin rows (before ▸ C.forest)
    have tip := (inherits M.nextDart).1
    have root := (inherits C.root).1
    change present.shore M.nextDart = shoreSide (publicBlockFaceHost x.val.val.graph (C.origin M.nextDart)) at tip
    change present.shore C.root = shoreSide (publicBlockFaceHost x.val.val.graph (C.origin C.root)) at root
    rw [← tip,← root,← mark]
    change present.shore ((C.current.componentPermutationSystem C.plane.1).left M.dart) =
      !(present.shore ((C.current.componentPermutationSystem C.plane.1).right M.dart))
    rw [present.shoreAtVertex,present.shoreAcrossEdge,Bool.not_not]

/-- Read the printed base, tip and terminal successor. -/
theorem fieldedEvenCheckerboardTraceProgram_terminalHostSlots (x : Input_checkerboardLastWhiteLeaf R)
    (plane : (source R x).IsPlane) (clock : ℕ) (active : clock < (trace R x).length)
    (C : FieldedCheckerboardCutRead (source R x) plane.1 ((trace R x).get ⟨clock,active⟩))
    (last : clock+1 = (trace R x).length) :
    let row := (trace R x).get ⟨clock,active⟩
    ∃ tip : Fin C.current.dartCount, C.origin tip ≠ C.origin C.root ∧
      foldedWhiteStepSlotsProgram.run row = ((C.origin C.root).val,(C.origin tip).val,(C.origin C.root).val,true) ∧
      row.2.2.1 = ([],(([],[]),0)) := by
  obtain ⟨tip,distinct,printed,_,empty⟩ :=
    fieldedEvenCheckerboardTraceProgram_terminalHostSlots_withShore R x plane clock active C last
  exact ⟨tip,distinct,printed,empty⟩

end SymPlGH.Record
