module

public import SymPlGH.Source.Numeric.NumericCheckerboardScheduleSize
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# Input-paid TM2 checkerboard schedule

The original rotation row gives the dense initial crosswalk and one
tick per original dart. A quadratic unary cap bounds the whole
threaded state on arbitrary input. The ordinary prefixes of a bounded
original map fit that cap, including all recorded primal and dual edits.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

abbrev NumericCheckerboardScheduleProgram.N := natBitEncoding
open NumericCheckerboardScheduleProgram
abbrev NumericCheckerboardScheduleProgram.U := unitBitEncoding
abbrev NumericCheckerboardScheduleProgram.Unary := unaryNatBitEncoding
abbrev NumericCheckerboardScheduleProgram.Row := listBitEncoding N
abbrev NumericCheckerboardScheduleProgram.Map := numericCheckerboardMapBits
abbrev NumericCheckerboardScheduleProgram.Rooted := numericCheckerboardMoveInputBits
abbrev NumericCheckerboardScheduleProgram.State := numericCheckerboardScheduleStateBits
abbrev NumericCheckerboardScheduleProgram.History := listBitEncoding numericCheckerboardEditBits

def NumericCheckerboardScheduleProgram.reset : NumericCheckerboardScheduleState := (([],(([],[]),0)),[])

noncomputable def initializeProgram :
    Program (NumericCheckerboardMap × ℕ) NumericCheckerboardScheduleState Rooted State := by
  let rooted := Program.identity Rooted
  let map := projectFirst Map N
  let rotation := (projectFirst Row Row).comp map
  let empty := constant Rooted Row []
  let origins := dartCrosswalkProgram.comp (rotation.fanout empty)
  let history := constant Rooted History []
  exact (origins.fanout rooted).fanout history

private theorem initializeProgram_run (map : NumericCheckerboardMap) (root : ℕ) :
    initializeProgram.run (map,root) = numericCheckerboardScheduleInitial map root := by
  simp [initializeProgram,numericCheckerboardScheduleInitial,dartCrosswalk]

/-- The complete schedule is a standard polynomial-time framed program
on the original rotation, pairing and root. -/
noncomputable def numericCheckerboardScheduleProgram :
    Program (NumericCheckerboardMap × ℕ) NumericCheckerboardScheduleState Rooted State := by
  let map := projectFirst Map N
  let rotation := (projectFirst Row Row).comp map
  let clock := (mapFramedList (constant N U ())).comp rotation
  let cap := physicalMonomialBudget Rooted 256 2
  let folded := (cappedThreadFold State U numericCheckerboardScheduleTickProgram reset).comp
    ((cap.fanout initializeProgram).fanout clock)
  exact (projectSecond Unary State).comp folded

/-- An explicit clock allows a live consumer to read the actual
intermediate checkerboard state. The root and original tables are
supplied in the same format as the full schedule. -/
def numericCheckerboardClockInputBits : BitEncoding ((NumericCheckerboardMap × ℕ) × List Unit) :=
  prodBitEncoding Rooted (listBitEncoding U)

/-- The TM2 program running the checkerboard schedule for as many steps as the unary clock allows. -/
noncomputable def numericCheckerboardScheduleWithClockProgram :
    Program ((NumericCheckerboardMap × ℕ) × List Unit) NumericCheckerboardScheduleState
      numericCheckerboardClockInputBits State := by
  let clockBits := listBitEncoding U
  let original := projectFirst Rooted clockBits
  let clock := projectSecond Rooted clockBits
  let cap := physicalMonomialBudget numericCheckerboardClockInputBits 256 2
  let folded := (cappedThreadFold State U numericCheckerboardScheduleTickProgram reset).comp
    ((cap.fanout (initializeProgram.comp original)).fanout clock)
  exact (projectSecond Unary State).comp folded

private theorem schedule_prefixCap {map : NumericCheckerboardMap} {root : ℕ}
    (bounded : NumericCheckerboardScheduleInputBound map root) {clock : List Unit}
    (fits : clock.length ≤ map.1.length) {size : ℕ} (encoded : map.1.length ≤ size)
    (used remaining : List Unit) (split : clock = used ++ remaining) :
    State.size (stateAfter numericCheckerboardScheduleTickProgram.run
      (numericCheckerboardScheduleInitial map root) used) ≤ 256*(size+1)^2 := by
  have length := congrArg List.length split
  simp only [List.length_append] at length
  have bound := numericCheckerboardSchedulePrefix_bound
    (numericCheckerboardScheduleInitial_bound map root bounded) used
  have usedSize := numericCheckerboardScheduleState_size_le bound (by omega)
  exact usedSize.trans (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left (Nat.succ_le_succ encoded) 2))

/-- All original prefixes fit the unary cap computed from their
original map and the requested clock. -/
theorem numericCheckerboardScheduleWithClockProgram_exact (map : NumericCheckerboardMap) (root : ℕ)
    (bounded : NumericCheckerboardScheduleInputBound map root) (clock : List Unit)
    (fits : clock.length ≤ map.1.length) :
    numericCheckerboardScheduleWithClockProgram.run ((map,root),clock) =
      stateAfter numericCheckerboardScheduleTickProgram.run (numericCheckerboardScheduleInitial map root) clock := by
  let size := numericCheckerboardClockInputBits.size ((map,root),clock)
  have read : map.1.length ≤ size := by
    have frames := length_le_listBitEncodingSize N map.1
    change map.1.length ≤ Row.size map.1 at frames
    simp only [size,numericCheckerboardClockInputBits,Rooted,numericCheckerboardMoveInputBits,
      numericCheckerboardMapBits,prodBitEncoding_size]
    change map.1.length ≤ 2*(2*(2*Row.size map.1+1+Row.size map.2)+1+N.size root)+1+
      (listBitEncoding U).size clock
    omega
  change ((cappedThreadFold State U numericCheckerboardScheduleTickProgram reset).run
    (((physicalMonomialBudget numericCheckerboardClockInputBits 256 2).run ((map,root),clock),
      initializeProgram.run (map,root)),clock)).2 = _
  rw [physicalMonomialBudget_run,initializeProgram_run,
    cappedThreadFold_run_of_prefixBound _ _ _ _ _ _ _ (schedule_prefixCap bounded fits read)]
  simp only [foldWords_eq_stateAfter]

private theorem guarded_run (map : NumericCheckerboardMap) (root : ℕ) :
    numericCheckerboardScheduleProgram.run (map,root) =
      ((cappedThreadFold State U numericCheckerboardScheduleTickProgram reset).run
        ((256 * (Rooted.size (map,root) + 1)^2,numericCheckerboardScheduleInitial map root),
          List.replicate map.1.length ())).2 := by
  change ((cappedThreadFold State U numericCheckerboardScheduleTickProgram reset).run
    (((physicalMonomialBudget Rooted 256 2).run (map,root),initializeProgram.run (map,root)),
      (mapFramedList (constant N U ())).run map.1)).2 = _
  have clock : map.1.map (constant N U ()).run = List.replicate map.1.length () := List.map_const'
  simp only [physicalMonomialBudget_run,initializeProgram_run,mapFramedList_run,clock]

/-- Under the original row bounds the guarded fold agrees exactly
with the literal sequence of selected updates. -/
theorem numericCheckerboardScheduleProgram_exact (map : NumericCheckerboardMap) (root : ℕ)
    (bounded : NumericCheckerboardScheduleInputBound map root) :
    numericCheckerboardScheduleProgram.run (map,root) =
      stateAfter numericCheckerboardScheduleTickProgram.run (numericCheckerboardScheduleInitial map root)
        (List.replicate map.1.length ()) := by
  rw [guarded_run]
  have size : map.1.length ≤ Rooted.size (map,root) := by
    have frames := length_le_listBitEncodingSize N map.1
    change map.1.length ≤ Row.size map.1 at frames
    simp only [Rooted,numericCheckerboardMoveInputBits,numericCheckerboardMapBits,prodBitEncoding_size]
    change map.1.length ≤ 2 * (2 * Row.size map.1 + 1 + Row.size map.2) + 1 + N.size root
    omega
  rw [cappedThreadFold_run_of_prefixBound State U numericCheckerboardScheduleTickProgram reset
    (numericCheckerboardScheduleInitial map root) _ _
    (schedule_prefixCap bounded (clock := List.replicate map.1.length ()) (by simp) size)]
  simp only [foldWords_eq_stateAfter]

end SymPlGH.Source
