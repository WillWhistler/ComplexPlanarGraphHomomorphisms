module

public import SymPlGH.Source.Checkerboard.CheckerboardMoveSourceForest
public import SymPlGH.Source.Numeric.NumericCheckerboardScheduleMateTrace
public import SymPlGH.Source.Numeric.NumericCheckerboardMoveContinuation
public import SymPlGH.Source.Checkerboard.CheckerboardContourRead

/-!
# The two printed edge lists read as forests on the original map

Both lists use the same canonical original edge type. The primal
endpoints are original vertex orbits and the dual endpoints original
face orbits. The crosswalk reads the active flags on that original map.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation SymPlGH.Algorithm.Pfaffian

variable (source : MapCode)

/-- Original edges listed as primal contractions in this prefix. -/
def checkerboardPrimalEdges (history : List NumericCheckerboardEdit) : Set source.CanonicalEdgeDart :=
  {edge | edge.val.val ∈ history.flatMap (fun edit => edit.2.1)}

/-- Original edges listed as dual contractions in this prefix. -/
def checkerboardDualEdges (history : List NumericCheckerboardEdit) : Set source.CanonicalEdgeDart :=
  {edge | edge.val.val ∈ history.flatMap (fun edit => edit.2.2)}

/-- The input-coordinate word of the two displayed original pairs. -/
def checkerboardOriginalPairWord (a b : Fin source.dartCount) : List ℕ :=
  [a.val,b.val,(source.pairing a).val,(source.pairing b).val]

private theorem edgeName_eq_iff (x y : source.CanonicalEdgeDart) : x.val.val = y.val.val ↔ x = y :=
  ⟨fun eq => Subtype.ext (Fin.ext eq),fun eq => congrArg (fun e : source.CanonicalEdgeDart => e.val.val) eq⟩

/-- A single literal record appends its displayed original edges to
the two forests in the roles given by the move tag. -/
theorem checkerboardEdgeSets_append (well : source.WellFormed) (history : List NumericCheckerboardEdit)
    (kind : Fin 3) (a b : Fin source.dartCount) :
    let first := source.checkerboardEdgeName well a
    let second := source.checkerboardEdgeName well b
    let next := history ++ [numericCheckerboardEdit kind (source.checkerboardOriginalPairWord a b)]
    source.checkerboardPrimalEdges next =
      (if kind = 0 then insert second (insert first (source.checkerboardPrimalEdges history))
        else if kind = 1 then source.checkerboardPrimalEdges history
        else insert first (source.checkerboardPrimalEdges history)) ∧
    source.checkerboardDualEdges next =
      (if kind = 0 then source.checkerboardDualEdges history
        else if kind = 1 then insert second (insert first (source.checkerboardDualEdges history))
        else insert second (source.checkerboardDualEdges history)) := by
  have named (edge : source.CanonicalEdgeDart) (dart : Fin source.dartCount) :
      edge.val.val = min dart.val (source.pairing dart).val ↔ edge = source.checkerboardEdgeName well dart := by
    rw [← source.checkerboardEdgeName_val well dart]
    exact source.edgeName_eq_iff _ _
  have literal (tag : Fin 3) : numericCheckerboardEdit tag (source.checkerboardOriginalPairWord a b) =
      let first := min a.val (source.pairing a).val
      let second := min b.val (source.pairing b).val
      ((tag,source.checkerboardOriginalPairWord a b),if tag = 0 then ([first,second],[])
        else if tag = 1 then ([],[first,second]) else ([first],[second])) := rfl
  fin_cases kind <;> constructor <;> ext edge <;>
    simp [checkerboardPrimalEdges,checkerboardDualEdges,literal,named,or_assoc,or_comm,or_left_comm]

/-- The active map represented by the numbered state reads both of
its orbit equivalences as connectivity in the two original forests. -/
structure CheckerboardForestRead (well : source.WellFormed) (state : NumericCheckerboardScheduleState)
    (current : MapCode) (valid : current.WellFormed) (origin : Fin current.dartCount → Fin source.dartCount) : Prop where
  address : ∀ d, (origin d).val = state.1.1[d.val]?.getD 0
  primal : source.CheckerboardOrbitForest (source.rotationPermutation well)
    (current.rotationPermutation valid) origin (source.checkerboardPrimalEdges state.2)
  dual : source.CheckerboardOrbitForest (source.rotationPermutation well * source.pairingPermutation well)
    (current.rotationPermutation valid * current.pairingPermutation valid) origin (source.checkerboardDualEdges state.2)
  contours : CheckerboardContourRead well (current.componentPermutationSystem valid) origin
    (source.checkerboardPrimalEdges state.2) (source.checkerboardDualEdges state.2)

/-- The initial schedule state has a forest read of the source. -/
theorem checkerboardForestRead_initial (well : source.WellFormed) (root : ℕ) :
    source.CheckerboardForestRead well (numericCheckerboardScheduleInitial source.checkerboardMoveRows root)
      source well id where
  address d := by
    change d.val = (List.range (numericSuccessorTable source.rotation).length)[d.val]?.getD 0
    rw [numericSuccessorTable_length]
    have bound : d.val < (List.range source.dartCount).length := by rw [List.length_range]; exact d.isLt
    rw [List.getElem?_eq_getElem bound,List.getElem_range]
    rfl
  primal := by
    simpa only [numericCheckerboardScheduleInitial,checkerboardPrimalEdges,List.flatMap_nil,List.not_mem_nil,
      Set.ofPred_false] using source.checkerboardOrbitForest_initial (source.rotationPermutation well)
  dual := by
    simpa only [numericCheckerboardScheduleInitial,checkerboardDualEdges,List.flatMap_nil,List.not_mem_nil,
      Set.ofPred_false] using source.checkerboardOrbitForest_initial (source.rotationPermutation well * source.pairingPermutation well)
  contours := by
    simpa only [numericCheckerboardScheduleInitial,checkerboardPrimalEdges,checkerboardDualEdges,
      List.flatMap_nil,List.not_mem_nil,Set.ofPred_false] using checkerboardContourRead_initial well

/-- The forest read of the current map reads the mates of the original darts. -/
theorem checkerboardForest_mate_read (state : NumericCheckerboardScheduleState) (current : MapCode)
    (origin : Fin current.dartCount → Fin source.dartCount)
    (address : ∀ d, (origin d).val = state.1.1[d.val]?.getD 0)
    (rows : state.1.2.1 = current.checkerboardMoveRows)
    (pairing : NumericCheckerboardOriginalPairing (numericSuccessorTable source.pairing) state) (d : Fin current.dartCount) :
    origin (current.pairing d) = source.pairing (origin d) := by
  have fit : d.val < state.1.2.1.1.length := by rw [rows,numericSuccessorTable_length]; exact d.isLt
  have paired := pairing d.val fit
  change state.1.1[(state.1.2.1.2[d.val]?.getD 0)]?.getD 0 =
    (numericSuccessorTable source.pairing)[(state.1.1[d.val]?.getD 0)]?.getD 0 at paired
  rw [rows] at paired
  change state.1.1[((numericSuccessorTable current.pairing)[d.val]?.getD 0)]?.getD 0 = _ at paired
  rw [numericSuccessorTable_getD,← address d,numericSuccessorTable_getD] at paired
  exact Fin.ext ((address _).trans paired)

/-- The exact new record uses the original mate relation. -/
theorem checkerboardForest_advance_history (state : NumericCheckerboardScheduleState) (current : MapCode)
    (origin : Fin current.dartCount → Fin source.dartCount)
    (address : ∀ d, (origin d).val = state.1.1[d.val]?.getD 0)
    (rows : state.1.2.1 = current.checkerboardMoveRows)
    (pairing : NumericCheckerboardOriginalPairing (numericSuccessorTable source.pairing) state)
    (kind : Fin 3) (dart : Fin current.dartCount) :
    let next := if kind = 1 then current.faceRotation dart else current.rotation dart
    (numericCheckerboardScheduleAdvance state (kind,dart.val)).2 = state.2 ++
      [numericCheckerboardEdit kind (source.checkerboardOriginalPairWord (origin dart) (origin next))] := by
  let next := if kind = 1 then current.faceRotation dart else current.rotation dart
  have literal := numericCheckerboardRetiredOriginalDarts_originalPairing
    (numericSuccessorTable source.pairing) state pairing current rows kind dart
  change numericCheckerboardRetiredOriginalDarts state (kind,dart.val) =
    [state.1.1[dart.val]?.getD 0,state.1.1[next.val]?.getD 0,
      (numericSuccessorTable source.pairing)[(state.1.1[dart.val]?.getD 0)]?.getD 0,
      (numericSuccessorTable source.pairing)[(state.1.1[next.val]?.getD 0)]?.getD 0] at literal
  rw [← address dart,← address next,numericSuccessorTable_getD,numericSuccessorTable_getD] at literal
  rw [numericCheckerboardScheduleAdvance_history,literal]
  rfl

/-- Reading a survivor through the local crosswalk and then the
previous crosswalk gives the composed original address. -/
theorem checkerboardForest_advance_address (state : NumericCheckerboardScheduleState) (current : MapCode)
    (origin : Fin current.dartCount → Fin source.dartCount)
    (address : ∀ d, (origin d).val = state.1.1[d.val]?.getD 0)
    (move : NumericCheckerboardMoveAddress) {m : ℕ} (retained : Fin m → Fin current.dartCount)
    (row : List ℕ) (count : row.length = m)
    (exactRow : (numericCheckerboardLocalCut state.1.2.1 state.1.2.2 move).1 = row)
    (exactDart : ∀ i : Fin m, (retained i).val = row[i.val]?.getD 0) (i : Fin m) :
    (origin (retained i)).val = (numericCheckerboardScheduleAdvance state move).1.1[i.val]?.getD 0 := by
  change (origin (retained i)).val =
    (((numericCheckerboardLocalCut state.1.2.1 state.1.2.2 move).1.map
      (fun d => state.1.1[d]?.getD 0))[i.val]?.getD 0)
  rw [exactRow,address,exactDart,List.getElem?_map]
  have inside : i.val < row.length := count.symm ▸ i.isLt
  rw [List.getElem?_eq_getElem inside]
  rfl

end SymPlGH.Source.MapCode
