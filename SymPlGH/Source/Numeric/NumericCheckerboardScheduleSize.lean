module

public import SymPlGH.Source.Numeric.NumericCheckerboardLocalCutShape
public import SymPlGH.Complexity.Structured.ThreadedListFold

/-!
# Original rows pay for every prefix of the checkerboard schedule

The three active rows never get longer than the source dart row.
Each successful tick adds one record with four original dart numbers
and at most two numbers in either of its two edge lists. A single
quadratic cap therefore bounds the entire encoded schedule state.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.TM2ThreadedListFold

private abbrev NatWord := natBitEncoding
private abbrev Row := listBitEncoding NatWord
private abbrev History := listBitEncoding numericCheckerboardEditBits

def NumberBounds (bound width : ℕ) (row : List ℕ) : Prop :=
  row.length ≤ width ∧ ∀ x ∈ row, x ≤ bound

def EditBounds (budget : ℕ) (record : NumericCheckerboardEdit) : Prop :=
  NumberBounds budget 4 record.1.2 ∧ NumberBounds budget 2 record.2.1 ∧ NumberBounds budget 2 record.2.2

/-- Numerical bounds sufficient for the physical iteration cap.
The clock counts consumed entries, whether or not a move occurred. -/
structure NumericCheckerboardScheduleBound (budget ticks : ℕ) (state : NumericCheckerboardScheduleState) : Prop where
  origins : NumberBounds budget budget state.1.1
  rotation : NumberBounds budget budget state.1.2.1.1
  pairing : NumberBounds budget budget state.1.2.1.2
  root : state.1.2.2 ≤ budget
  historyLength : state.2.length ≤ ticks
  history : ∀ record ∈ state.2, EditBounds budget record

/-- The source rotation frames bound every source index, including
the zero sentinel of an empty map. -/
def NumericCheckerboardScheduleInputBound (map : NumericCheckerboardMap) (root : ℕ) : Prop :=
  (∀ x ∈ map.1, x ≤ map.1.length) ∧ NumberBounds map.1.length map.1.length map.2 ∧ root ≤ map.1.length

/-- The schedule input of a map code satisfies the input size bound. -/
theorem numericCheckerboardScheduleInputBound_mapCode (code : MapCode) (root : Fin code.dartCount) :
    NumericCheckerboardScheduleInputBound (numericSuccessorTable code.rotation,numericSuccessorTable code.pairing)
      root.val := by
  have entries (step : Fin code.dartCount → Fin code.dartCount) :
      ∀ value ∈ numericSuccessorTable step, value ≤ code.dartCount := by
    intro value member
    obtain ⟨dart,rfl⟩ := List.mem_ofFn.mp member
    exact (step dart).isLt.le
  unfold NumericCheckerboardScheduleInputBound NumberBounds
  simp only [numericSuccessorTable_length]
  exact ⟨entries _,⟨le_rfl,entries _⟩,root.isLt.le⟩

/-- A bounded input gives an initial schedule state within the bound. -/
theorem numericCheckerboardScheduleInitial_bound (map : NumericCheckerboardMap) (root : ℕ)
    (bounded : NumericCheckerboardScheduleInputBound map root) :
    NumericCheckerboardScheduleBound map.1.length 0 (numericCheckerboardScheduleInitial map root) where
  origins := ⟨by simp [numericCheckerboardScheduleInitial],fun _ mem => (List.mem_range.mp mem).le⟩
  rotation := ⟨le_rfl,bounded.1⟩
  pairing := bounded.2.1
  root := bounded.2.2
  historyLength := le_rfl
  history := by simp [numericCheckerboardScheduleInitial]

private theorem editBounds_of_word (budget : ℕ) (kind : Fin 3) (word : List ℕ)
    (darts : NumberBounds budget 4 word) : EditBounds budget (numericCheckerboardEdit kind word) := by
  refine ⟨darts,?_⟩
  have value (i : ℕ) : word[i]?.getD 0 ≤ budget := numberedRowRead_le darts.2 i
  have first : min (word[0]?.getD 0) (word[2]?.getD 0) ≤ budget := (min_le_left _ _).trans (value 0)
  have second : min (word[1]?.getD 0) (word[3]?.getD 0) ≤ budget := (min_le_left _ _).trans (value 1)
  fin_cases kind <;> simp [numericCheckerboardEdit,NumberBounds,first,second]

private theorem advance_bound {budget ticks : ℕ} {state : NumericCheckerboardScheduleState}
    (old : NumericCheckerboardScheduleBound budget ticks state) (address : NumericCheckerboardMoveAddress) :
    NumericCheckerboardScheduleBound budget (ticks + 1) (numericCheckerboardScheduleAdvance state address) := by
  let map := state.1.2.1
  let cut := numericCheckerboardLocalCut map state.1.2.2 address
  let read := fun dart : ℕ => state.1.1[dart]?.getD 0
  let erased := (numericCheckerboardErased map address).map read
  have shape := numericCheckerboardLocalCut_shape map state.1.2.2 address
  have small : cut.1.length ≤ budget :=
    (numericCheckerboardLocalCut_count_le map state.1.2.2 address).trans old.rotation.1
  have readBound (row : List ℕ) : ∀ x ∈ row.map read, x ≤ budget := by
    intro x member
    obtain ⟨index,_,rfl⟩ := List.mem_map.mp member
    exact numberedRowRead_le old.origins.2 index
  have erasedBound : NumberBounds budget 4 erased :=
    ⟨by simp [erased],readBound _⟩
  refine {
    origins := ⟨by simpa only [numericCheckerboardScheduleAdvance,List.length_map] using small,readBound _⟩
    rotation := ⟨shape.rotationLength.le.trans small,fun x mem => (shape.rotationBound x mem).trans small⟩
    pairing := ⟨shape.pairingLength.le.trans small,fun x mem => (shape.pairingBound x mem).trans small⟩
    root := shape.rootBound.trans small
    historyLength := ?_
    history := ?_ }
  · simp only [numericCheckerboardScheduleAdvance,List.length_append,List.length_singleton]
    exact Nat.add_le_add_right old.historyLength _
  · intro entry listed
    change entry ∈ state.2 ++ [numericCheckerboardEdit address.1 erased] at listed
    rw [List.mem_append,List.mem_singleton] at listed
    rcases listed with earlier | rfl
    · exact old.history _ earlier
    · exact editBounds_of_word budget address.1 erased erasedBound

/-- A schedule tick keeps the state within the budget. -/
theorem numericCheckerboardScheduleTick_bound {budget ticks : ℕ} {state : NumericCheckerboardScheduleState}
    (old : NumericCheckerboardScheduleBound budget ticks state) (tick : Unit) :
    NumericCheckerboardScheduleBound budget (ticks + 1) (numericCheckerboardScheduleTickProgram.run (state,tick)) := by
  rw [numericCheckerboardScheduleTickProgram_run]
  cases numericCheckerboardMoveSelectorProgram.run state.1.2 with
  | none => exact {old with historyLength := old.historyLength.trans (Nat.le_succ _)}
  | some address => exact advance_bound old address

/-- Running ticks keeps the schedule state within the bound with the step count advanced. -/
theorem numericCheckerboardSchedulePrefix_bound {budget previous : ℕ} {state : NumericCheckerboardScheduleState}
    (old : NumericCheckerboardScheduleBound budget previous state) (clock : List Unit) :
    NumericCheckerboardScheduleBound budget (previous + clock.length)
      (stateAfter numericCheckerboardScheduleTickProgram.run state clock) := by
  induction clock generalizing previous state with
  | nil => simpa [stateAfter] using old
  | cons tick clock ih =>
    have next := ih (numericCheckerboardScheduleTick_bound old tick)
    have add : previous + 1 + clock.length = previous + (clock.length + 1) := by omega
    rw [add] at next
    simpa only [stateAfter,List.length_cons,List.foldl_cons] using next

private theorem rowSize_le {budget width : ℕ} {row : List ℕ} (bound : NumberBounds budget width row) :
    Row.size row ≤ 2 * (width * (budget + 1) + 1) := by
  have size (x : ℕ) (member : x ∈ row) : NatWord.size x ≤ budget := by
    rw [natBitEncoding_size_eq_natSize]
    exact (natSize_le_self _).trans (bound.2 x member)
  exact (listBitEncoding_size_le NatWord row budget size).trans
    (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_right _ bound.1) 1))

private theorem recordSize_le {budget : ℕ} {record : NumericCheckerboardEdit}
    (bound : EditBounds budget record) : numericCheckerboardEditBits.size record ≤ 56 * (budget + 1) := by
  have dartBits := rowSize_le bound.1
  have primalBits := rowSize_le bound.2.1
  have dualBits := rowSize_le bound.2.2
  have tagBits : (finBitEncoding 3).size record.1.1 ≤ 2 := by
    change (natBitEncoding.size record.1.1.val) ≤ 2
    rw [natBitEncoding_size_eq_natSize]
    exact (natSize_le_self _).trans (by have := record.1.1.isLt; omega)
  simp only [numericCheckerboardEditBits,prodBitEncoding_size]
  change 2 * (2 * (finBitEncoding 3).size record.1.1 + 1 + Row.size record.1.2) + 1 +
    (2 * Row.size record.2.1 + 1 + Row.size record.2.2) ≤ _
  omega

/-- Explicit quadratic bit bound for the entire state, including the
original-coordinate history, while at most one tick per initial dart
has been consumed. -/
theorem numericCheckerboardScheduleState_size_le {budget ticks : ℕ} {state : NumericCheckerboardScheduleState}
    (bounded : NumericCheckerboardScheduleBound budget ticks state) (clock : ticks ≤ budget) :
    numericCheckerboardScheduleStateBits.size state ≤ 256 * (budget + 1)^2 := by
  have originBits := rowSize_le bounded.origins
  have rotationBits := rowSize_le bounded.rotation
  have pairingBits := rowSize_le bounded.pairing
  have rootBits : NatWord.size state.1.2.2 ≤ budget := by
    rw [natBitEncoding_size_eq_natSize]
    exact (natSize_le_self _).trans bounded.root
  have wordBits := listBitEncoding_size_le numericCheckerboardEditBits state.2
    (56 * (budget + 1)) (fun record mem => recordSize_le (bounded.history record mem))
  have historyBits : History.size state.2 ≤ 2 * (budget * (56 * (budget + 1) + 1) + 1) :=
    wordBits.trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (bounded.historyLength.trans clock)) 1))
  simp only [numericCheckerboardScheduleStateBits,prodBitEncoding_size]
  change 2 * (2 * Row.size state.1.1 + 1 +
    (2 * (2 * Row.size state.1.2.1.1 + 1 + Row.size state.1.2.1.2) + 1 + NatWord.size state.1.2.2)) + 1 +
      History.size state.2 ≤ _
  calc
    _ ≤ 16 * (2 * (budget * (budget + 1) + 1)) + 2 * budget + 11 +
      2 * (budget * (56 * (budget + 1) + 1) + 1) := by omega
    _ ≤ _ := by nlinarith [Nat.zero_le budget, Nat.zero_le (budget^2)]

end SymPlGH.Source
