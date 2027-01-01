module

public import SymPlGH.Problem.Fielded.FieldedCheckerboardTrace
public import SymPlGH.Source.Numeric.NumericCheckerboardRetiredDartsStayRetired
public import SymPlGH.Source.Numeric.NumericCheckerboardSourceForests
/-!
# Original selected edits in the marked checkerboard trace

A trace row selects its actual old cut in the dense live map and
reads it in the original dart names. The same cut determines the
successor frame and the exact retirement entry.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.TM2ThreadedListFold SymPlGH.TwoSorted

/-- The marked occurrence selected on one printed step, with the
original-coordinate reading of its old frame. -/
structure FieldedCheckerboardCutRead
    (source : MapCode) (well : source.WellFormed) (step : FieldedCheckerboardStep) where
  current : MapCode
  plane : current.IsPlane
  root : Fin current.dartCount
  origin : Fin current.dartCount → Fin source.dartCount
  colour : (current.componentPermutationSystem plane.1).CheckerboardColouring
  faceRead : ∀ d, colour.faceColour d = computedCheckerboardBit source (origin d)
  dart : Fin current.dartCount
  kind : Fin 3
  rows : step.1.1.1.2.1 = current.checkerboardMoveRows
  rootRead : root.val = step.1.1.1.2.2
  forest : source.CheckerboardForestRead well step.1.1 current plane.1 origin
  picked : numericCheckerboardMoveSelectorProgram.run step.1.1.1.2 = some (kind,dart.val)
  eligible : (current.componentPermutationSystem plane.1).EligibleCheckerboardMove root dart kind
  selected : step.2.1 = some (checkerboardPhysicalMoveKind kind (colour.faceColour dart),
    dart.val,(origin dart).val)
  advance : step.2.2 = numericCheckerboardScheduleAdvance step.1.1 (kind,dart.val)

namespace FieldedCheckerboardCutRead

variable {source : MapCode} {well : source.WellFormed} {step : FieldedCheckerboardStep}
  (C : FieldedCheckerboardCutRead source well step)

/-- The selected physical branch uses the face bit at the old dart. -/
abbrev physicalTag : Fin 5 := checkerboardPhysicalMoveKind C.kind (C.colour.faceColour C.dart)

/-- The other displayed flag is read by the face turn for a
bigon and by the root turn for either degree-two move. -/
def otherDart : Fin C.current.dartCount :=
  if C.kind = 1 then C.current.faceRotation C.dart else C.current.rotation C.dart

/-- The darts retired by the cut. -/
def retiredDarts : List ℕ := source.checkerboardOriginalPairWord (C.origin C.dart) (C.origin C.otherDart)

/-- The numeric edit of the cut. -/
def edit : NumericCheckerboardEdit := numericCheckerboardEdit C.kind C.retiredDarts

/-- The selected edit is the physical move of the current permutation system. -/
theorem physical :
    (C.current.componentPermutationSystem C.plane.1).PhysicalMoveAt C.colour C.root C.dart C.physicalTag :=
  (C.current.componentPermutationSystem C.plane.1).physicalMoveAt_of_eligible C.colour C.kind C.eligible

/-- The retired darts of a cut are the retired original darts of its step. -/
theorem original_retirement (paired : NumericCheckerboardOriginalPairing
    (numericSuccessorTable source.pairing) step.1.1) :
    C.retiredDarts = numericCheckerboardRetiredOriginalDarts step.1.1 (C.kind,C.dart.val) := by
  have literal := numericCheckerboardRetiredOriginalDarts_originalPairing
    (numericSuccessorTable source.pairing) step.1.1 paired C.current C.rows C.kind C.dart
  change _ = [step.1.1.1.1[C.dart.val]?.getD 0,step.1.1.1.1[C.otherDart.val]?.getD 0,
    (numericSuccessorTable source.pairing)[(step.1.1.1.1[C.dart.val]?.getD 0)]?.getD 0,
    (numericSuccessorTable source.pairing)[(step.1.1.1.1[C.otherDart.val]?.getD 0)]?.getD 0] at literal
  rw [← C.forest.address C.dart,← C.forest.address C.otherDart,numericSuccessorTable_getD,
    numericSuccessorTable_getD] at literal
  exact literal.symm

/-- One row extends the old retirement history with its exact
displayed pair word and its primal and dual edge labels. -/
theorem history (paired : NumericCheckerboardOriginalPairing (numericSuccessorTable source.pairing) step.1.1) :
    step.2.2.2 = step.1.1.2 ++ [C.edit] := by
  rw [C.advance,numericCheckerboardScheduleAdvance_history,← C.original_retirement paired]
  rfl

/-- The same move keeps exactly the old original names outside
its four-dart retirement row. -/
theorem retained (paired : NumericCheckerboardOriginalPairing (numericSuccessorTable source.pairing) step.1.1)
    (aligned : step.1.1.1.1.length = step.1.1.1.2.1.1.length)
    (distinct : step.1.1.1.1.Nodup) (orig : ℕ) :
    orig ∈ step.2.2.1.1 ↔ orig ∈ step.1.1.1.1 ∧ orig ∉ C.retiredDarts := by
  have displayed : ∀ i ∈ numericCheckerboardErased step.1.1.1.2.1 (C.kind,C.dart.val),
      i < step.1.1.1.2.1.1.length := by
    rw [C.rows,numericSuccessorTable_length]
    exact numericCheckerboardErased_mapCode_bounded C.current C.kind C.dart
  rw [C.advance,C.original_retirement paired]
  exact numericCheckerboardScheduleAdvance_mem_origins _ _ aligned distinct displayed orig

end FieldedCheckerboardCutRead

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

abbrev FieldedCheckerboardChronologicalCut.Input := FieldedEvenEdgefulInput R
open FieldedCheckerboardChronologicalCut
abbrev FieldedCheckerboardChronologicalCut.source (x : Input R) := publicBlockFaceMap x.val.val.graph
abbrev FieldedCheckerboardChronologicalCut.trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x
abbrev FieldedCheckerboardChronologicalCut.prefixAt (x : Input R) (clock : ℕ) :=
  fieldedEvenCheckerboardSchedulePrefix R x (List.replicate clock ())

/-- The chronological row is computed from its actual tick
prefix and the original fielded input. -/
theorem fieldedEvenCheckerboardTraceProgram_at (x : Input R) (clock : ℕ)
    (active : clock < (trace R x).length) :
    (trace R x).get ⟨clock,active⟩ =
      (fieldedEvenCheckerboardStepProgram R).run (x,List.replicate clock ()) := by
  simp only [trace,fieldedEvenCheckerboardTraceProgram_exact,List.get_eq_getElem,
    List.getElem_map,List.getElem_range]

private theorem fits_clock (x : Input R) (plane : (source R x).IsPlane) (clock : ℕ)
    (active : clock < (trace R x).length) : clock ≤ (source R x).dartCount := by
  exact active.le.trans ((fieldedEvenCheckerboardTraceProgram_length R x plane).le.trans (Nat.div_le_self ..))

/-- Each printed step has exactly the two adjacent prefixes,
also when its successor is the terminal isolated vertex. -/
theorem fieldedEvenCheckerboardTraceProgram_prefixes (x : Input R) (plane : (source R x).IsPlane)
    (clock : ℕ) (active : clock < (trace R x).length) :
    let step := (trace R x).get ⟨clock,active⟩
    step.1.1 = prefixAt R x clock ∧ step.2.2 = prefixAt R x (clock+1) := by
  have fits := fits_clock R x plane clock active
  rw [fieldedEvenCheckerboardTraceProgram_at]
  rw [fieldedEvenCheckerboardStepProgram_exact R x _ (by simpa only [List.length_replicate] using fits)]
  refine ⟨rfl,?_⟩
  change fieldedEvenCheckerboardSchedulePrefix R x (List.replicate clock () ++ [()]) =
    fieldedEvenCheckerboardSchedulePrefix R x (List.replicate (clock+1) ())
  rw [List.replicate_add,List.replicate_one]

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardStepProgram
  numericCheckerboardScheduleAdvance fieldedEvenCheckerboardTraceProgram
  numericCheckerboardPhysicalBranchProgram numericCheckerboardMoveSelectorProgram

/-- Recover the typed selected cut from the actual printed row.
The current and original addresses are obtained from its own
selected dart. The successor is computed at the same selection. -/
theorem fieldedEvenCheckerboardTraceProgram_cut (x : Input R) (plane : (source R x).IsPlane)
    (clock : ℕ) (active : clock < (trace R x).length) :
    Nonempty (FieldedCheckerboardCutRead (source R x) plane.1 ((trace R x).get ⟨clock,active⟩)) := by
  let step := (trace R x).get ⟨clock,active⟩
  let old := prefixAt R x clock
  let used := List.replicate clock ()
  let seeded := ((fieldedEvenCheckerboardSeedProgram R).run x).val
  let bits := List.ofFn (computedCheckerboardBit (source R x))
  have fits : used.length ≤ (source R x).dartCount := by
    simp only [used,List.length_replicate]
    exact fits_clock R x plane clock active
  have exactStep : step = ((old,physicalCornerTurnProgram.run ((numericCheckerboardTables (source R x),
      old.1.2.1),old.1.1)),(numericCheckerboardPhysicalBranchProgram.run (old.1,bits),
        fieldedEvenCheckerboardSchedulePrefix R x (used ++ [()]))) :=
    (fieldedEvenCheckerboardTraceProgram_at R x clock active).trans
      (fieldedEvenCheckerboardStepProgram_exact R x used fits)
  obtain ⟨current,currentPlane,root,origin,_,_,_,rows,atRoot,forest,_,_⟩ :=
    fieldedEvenCheckerboardTraceProgram_selects R x plane clock active
  have old_read : step.1.1 = old := congrArg (fun s : FieldedCheckerboardStep => s.1.1) exactStep
  have oldRows : old.1.2.1 = current.checkerboardMoveRows := old_read ▸ rows
  have oldRoot : root.val = old.1.2.2 := old_read ▸ atRoot
  have oldForest : (source R x).CheckerboardForestRead plane.1 old current currentPlane.1 origin :=
    old_read ▸ forest
  obtain ⟨colour,inherited⟩ := fieldedEvenCheckerboardSchedulePrefix_read_colours R x plane used
    currentPlane origin oldRows oldForest
  obtain ⟨kind,number,bound,pick,eligible⟩ := current.numericCheckerboardMoveSelector_total currentPlane colour root
  let d : Fin current.dartCount := ⟨number,bound⟩
  have oldPick : numericCheckerboardMoveSelectorProgram.run old.1.2 = some (kind,d.val) := by
    rw [show old.1.2 = (current.checkerboardMoveRows,root.val) from Prod.ext oldRows oldRoot.symm]
    exact pick
  have choice : numericCheckerboardMoveSelectorProgram.run step.1.1.1.2 = some (kind,d.val) :=
    old_read.symm ▸ oldPick
  have faceBit : bits[(origin d).val]?.getD false = colour.faceColour d := by
    have exactBit : bits[(origin d).val]?.getD false =
      (publicBlockCheckerboardColouring x.val.val.graph plane.1 seeded.success).faceColour (origin d) := by
      simp only [bits,List.getElem?_ofFn,(origin d).isLt,↓reduceDIte,Option.getD_some]
      rfl
    exact exactBit.trans (inherited d).2.symm
  have printed : step.2.1 = some (checkerboardPhysicalMoveKind kind (colour.faceColour d),d.val,(origin d).val) := by
    rw [exactStep]
    change numericCheckerboardPhysicalBranchProgram.run (old.1,bits) = _
    rw [numericCheckerboardPhysicalBranchProgram_run,oldPick,Option.map_some,
      numericCheckerboardPhysicalMoveProgram_run,← oldForest.address d,faceBit]
  have advance : step.2.2 = numericCheckerboardScheduleAdvance step.1.1 (kind,d.val) := by
    rw [exactStep]
    change fieldedEvenCheckerboardSchedulePrefix R x (used ++ [()]) = numericCheckerboardScheduleAdvance old _
    unfold fieldedEvenCheckerboardSchedulePrefix
    rw [stateAfter_append_singleton]
    change numericCheckerboardScheduleTickProgram.run (old,()) = _
    rw [numericCheckerboardScheduleTickProgram_run,oldPick]
  exact ⟨⟨current,currentPlane,root,origin,colour,(fun a => (inherited a).2),d,kind,rows,atRoot,forest,
    choice,eligible,printed,advance⟩⟩

end SymPlGH.Record
