module

public import SymPlGH.Problem.Chronological.ChronologicalOriginalCutColours
public import SymPlGH.Problem.Fielded.FieldedBlackLeafRetirement

/-!
# The sole detached root of an actual black leaf petal

The outside face remains black. If both petal endpoints had
degree two then the old root could only sit on the other,
white side. The physical retirement read therefore uses just
the named tip before the actual live successor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.PermutationSystem
open SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted

namespace FieldedCheckerboardCutRead

variable {source : MapCode} {well : source.WellFormed} {step : FieldedCheckerboardStep}
  (C : FieldedCheckerboardCutRead source well step)

/-- A black-leaf cut has kind two. -/
theorem black_leaf_kind (tag : C.physicalTag = 2) : C.kind = 2 := by
  change checkerboardPhysicalMoveKind C.kind (C.colour.faceColour C.dart) = 2 at tag
  generalize C.kind = k at tag ⊢
  generalize C.colour.faceColour C.dart = bit at tag
  fin_cases k <;> cases bit <;> simp_all [checkerboardPhysicalMoveKind]

theorem black_leaf_eligible (tag : C.physicalTag = 2) :
    (C.current.componentPermutationSystem C.plane.1).LeafMove C.root C.dart ∧
      C.colour.faceColour C.dart = true := by
  have valid := C.physical
  rw [tag] at valid
  simpa [PhysicalMoveAt] using valid

/-- The black petal is the same cut as the one found by the
printed selector. -/
def blackLeaf (tag : C.physicalTag = 2) : (C.current.componentPermutationSystem C.plane.1).LeafCut :=
  ⟨C.colour,C.root,C.dart,(C.black_leaf_eligible tag).1⟩

/-- The selected black leaf lies on a black face. -/
theorem blackLeaf_face (tag : C.physicalTag = 2) :
    (C.blackLeaf tag).colouring.faceColour (C.blackLeaf tag).dart = true :=
  (C.black_leaf_eligible tag).2

/-- A black-leaf step picks the dart and origin of the leaf. -/
theorem blackLeaf_picked (tag : C.physicalTag = 2) : step.2.1 = some (2,C.dart.val,(C.origin C.dart).val) :=
  C.selected.trans (congrArg some (Prod.ext tag rfl))

/-- A black petal cannot delete the whole rooted core when the
protected outside face stays black. -/
theorem blackLeaf_base_moves (tag : C.physicalTag = 2) (exterior : C.colour.faceColour C.root = true) :
    let M := C.blackLeaf tag
    M.afterDisk.left M.attachment ≠ M.attachment := by
  let M := C.blackLeaf tag
  have black := C.blackLeaf_face tag
  have root_ne_firstMate : M.root ≠ M.firstMate := by
    intro same
    have white := (M.petal_blackFlags black).2.1
    have blackRoot : M.colouring.faceColour M.root = true := exterior
    rw [same,white] at blackRoot
    contradiction
  have keep : M.root ∉ M.erased := by
    simp [LeafCut.erased,M.root_ne_dart,M.root_ne_next,M.root_ne_secondMate,root_ne_firstMate]
  have planar := C.current.componentPermutationSystem_planarEulerMeasure_zero C.plane.1
    ((C.current.isPlanar_iff_isPlane_of_connected C.plane.2.2.1 C.plane.2.1).mpr C.plane)
  have connected := (C.current.componentPermutationSystem_componentCount C.plane.1).trans
    (C.current.componentCount_eq_one_of_connected C.plane.2.2.1 C.plane.2.1)
  dsimp only
  intro fixed
  let empty := (M.blackLeaf_terminal planar connected fixed).1
  exact empty.false (M.survivorEquiv.symm ⟨M.root,keep⟩)

/-- The core update is the same numbered leaf splice on either
face colour. Its root is the retained attachment or zero when
the two-cycle is deleted. -/
theorem leaf_successor (kind : C.kind = 2) (M : (C.current.componentPermutationSystem C.plane.1).LeafCut)
    (oldRoot : M.root = C.root) (oldDart : M.dart = C.dart) :
    step.2.2.1 = (M.originalIndices.map (fun i => step.1.1.1.1[i]?.getD 0),
      (M.numberedAfter.checkerboardMoveRows,
        if moved : M.afterDisk.left M.attachment ≠ M.attachment then (M.number (M.afterRoot moved)).val else 0)) := by
  have planar := C.current.componentPermutationSystem_planarEulerMeasure_zero C.plane.1
    ((C.current.isPlanar_iff_isPlane_of_connected C.plane.2.2.1 C.plane.2.1).mpr C.plane)
  have connected := (C.current.componentPermutationSystem_componentCount C.plane.1).trans
    (C.current.componentCount_eq_one_of_connected C.plane.2.2.1 C.plane.2.1)
  have numeric := M.numericLeafUpdate_correct planar connected
  rw [numericDegreeTwoUpdateProgram_run] at numeric
  change numericDegreeTwoUpdate C.current.checkerboardMoveRows M.dart.val M.root.val = _ at numeric
  rw [C.advance,kind]
  change (let cut := numericCheckerboardLocalCut step.1.1.1.2.1 step.1.1.1.2.2 (2,C.dart.val)
    (cut.1.map (fun i => step.1.1.1.1[i]?.getD 0),cut.2)) = _
  rw [C.rows,← C.rootRead,numericCheckerboardLocalCut,ite_eq_right (show (2 : Fin 3) ≠ 1 by decide)]
  change (let cut := numericDegreeTwoUpdate C.current.checkerboardMoveRows C.dart.val C.root.val
    (cut.1.map (fun i => step.1.1.1.1[i]?.getD 0),cut.2)) = _
  rw [← oldDart,← oldRoot,numeric]

end FieldedCheckerboardCutRead

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

abbrev ChronologicalBlackLeafSelection.Input := FieldedEvenEdgefulInput R
open ChronologicalBlackLeafSelection
abbrev ChronologicalBlackLeafSelection.source (x : Input R) := publicBlockFaceMap x.val.val.graph
abbrev ChronologicalBlackLeafSelection.trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  numericCheckerboardScheduleAdvance blackLeafStepRootsProgram

/-- The actual black leaf emits just its original tip for
completion, with the precise crosswalk of the live successor. -/
theorem fieldedEvenCheckerboardTraceProgram_blackLeafOneRoot (x : Input R) (plane : (source R x).IsPlane)
    (clock : ℕ) (active : clock < (trace R x).length)
    (C : FieldedCheckerboardCutRead (source R x) plane.1 ((trace R x).get ⟨clock,active⟩))
    (tag : C.physicalTag = 2) :
    let step := (trace R x).get ⟨clock,active⟩
    let M := C.blackLeaf tag
    ∃ (moved : M.afterDisk.left M.attachment ≠ M.attachment),
      blackLeafStepRootsProgram.run step = [(C.origin M.dart).val] ∧
      step.2.2.1 = (M.originalIndices.map (fun i => step.1.1.1.1[i]?.getD 0),
         (M.numberedAfter.checkerboardMoveRows,(M.number (M.afterRoot moved)).val)) ∧
      ∃ later : clock+1 < (trace R x).length,
        ∃ next : FieldedCheckerboardCutRead (source R x) plane.1 ((trace R x).get ⟨clock+1,later⟩),
          step.2.2 = ((trace R x).get ⟨clock+1,later⟩).1.1 ∧
          next.current = M.numberedAfter := by
  let step := (trace R x).get ⟨clock,active⟩
  let M := C.blackLeaf tag
  have blackRoot := fieldedEvenCheckerboardTraceProgram_blackRoot R x plane clock active C
  have moved : M.afterDisk.left M.attachment ≠ M.attachment := C.blackLeaf_base_moves tag blackRoot
  have completed := blackLeafStepRootsProgram_exact step M C.rows C.forest (C.blackLeaf_picked tag)
  change blackLeafStepRootsProgram.run step = (C.origin M.dart).val ::
    (if M.afterDisk.left M.attachment = M.attachment then [(C.origin M.firstMate).val] else []) at completed
  rw [ite_eq_right moved] at completed
  have exactNext : step.2.2.1 = (M.originalIndices.map (fun i => step.1.1.1.1[i]?.getD 0),
      (M.numberedAfter.checkerboardMoveRows,(M.number (M.afterRoot moved)).val)) := by
    simpa only [dite_eq_left moved] using C.leaf_successor (C.black_leaf_kind tag) M rfl rfl
  refine ⟨moved,completed,exactNext,?_⟩
  rcases fieldedEvenCheckerboardTraceProgram_after R x plane clock active with ⟨later,next,link⟩ | ⟨_,_,last⟩
  · have rows : step.2.2.1.2.1 = next.current.checkerboardMoveRows :=
      (congrArg (fun s : NumericCheckerboardScheduleState => s.1.2.1) link).trans next.rows
    rw [exactNext] at rows
    exact ⟨later,next,link,(checkerboardMoveRows_injective rows).symm⟩
  · have blank := congrArg (fun s : NumericDegreeTwoUpdate => s.2.1.1.length) last
    change step.2.2.1.2.1.1.length = 0 at blank
    rw [exactNext,numericSuccessorTable_length] at blank
    exact (Nat.ne_of_gt (Nat.zero_lt_of_lt (M.number (M.afterRoot moved)).isLt) blank).elim

end SymPlGH.Record
