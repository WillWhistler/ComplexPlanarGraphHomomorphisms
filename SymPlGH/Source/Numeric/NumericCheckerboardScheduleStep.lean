module

public import SymPlGH.Source.Numeric.NumericCheckerboardScheduleEdits
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.OptionTag

/-!
# One checkerboard schedule step

Run the selector on the current dense map. The new local crosswalk
is composed with the previous crosswalk into the input. Record the
same composition on the four affected darts before proceeding.
An empty scan leaves the complete state and history untouched.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Pfaffian

abbrev N_numericCheckerboardScheduleStep := natBitEncoding
abbrev NumericCheckerboardScheduleStep.U := unitBitEncoding
open NumericCheckerboardScheduleStep
abbrev NumericCheckerboardScheduleStep.Row := listBitEncoding N_numericCheckerboardScheduleStep
abbrev NumericCheckerboardScheduleStep.Kind := finBitEncoding 3
abbrev NumericCheckerboardScheduleStep.Address := numericCheckerboardMoveAddressBits
abbrev NumericCheckerboardScheduleStep.Choice := optionBitEncoding Address
abbrev NumericCheckerboardScheduleStep.Map := numericCheckerboardMapBits
abbrev NumericCheckerboardScheduleStep.Rooted := numericCheckerboardMoveInputBits
abbrev NumericCheckerboardScheduleStep.Cut := numericDegreeTwoUpdateBits
abbrev NumericCheckerboardScheduleStep.Edit := numericCheckerboardEditBits
abbrev NumericCheckerboardScheduleStep.History := listBitEncoding Edit

/-- The current-to-original crosswalk, current map and root,
followed by the chronological list of original-coordinate edits. -/
abbrev NumericCheckerboardScheduleState := NumericDegreeTwoUpdate × List NumericCheckerboardEdit

/-- The bit encoding of schedule states: the current cut and the history. -/
abbrev numericCheckerboardScheduleStateBits : BitEncoding NumericCheckerboardScheduleState :=
  prodBitEncoding Cut History

abbrev NumericCheckerboardScheduleStep.State := numericCheckerboardScheduleStateBits

/-- Before any moves, dense addresses are already original addresses. -/
def numericCheckerboardScheduleInitial (map : NumericCheckerboardMap) (root : ℕ) :
    NumericCheckerboardScheduleState :=
  ((List.range map.1.length,(map,root)),[])

/-- The local cut uses the face-dual writer for a bigon and the
vertex-splice writer for a degree-two or leaf corner. Its crosswalk
still names darts in the preceding map. -/
def numericCheckerboardLocalCut (map : NumericCheckerboardMap) (root : ℕ)
    (address : NumericCheckerboardMoveAddress) : NumericDegreeTwoUpdate :=
  if address.1 = 1 then
    let out := numericDegreeTwoUpdate (numericMapFaceTable map,map.2) address.2 root
    (out.1,((numericMapFaceTable out.2.1,out.2.1.2),out.2.2))
  else numericDegreeTwoUpdate map address.2 root

/-- The costed update at an already-selected address. -/
noncomputable def numericCheckerboardLocalCutProgram :
    Program ((NumericCheckerboardMap × ℕ) × NumericCheckerboardMoveAddress) NumericDegreeTwoUpdate
      (prodBitEncoding Rooted Address) Cut := by
  let rooted := projectFirst Rooted Address
  let address := projectSecond Rooted Address
  let map := (projectFirst Map N_numericCheckerboardScheduleStep).comp rooted
  let root := (projectSecond Map N_numericCheckerboardScheduleStep).comp rooted
  let kind := (projectFirst Kind N_numericCheckerboardScheduleStep).comp address
  let dart := (projectSecond Kind N_numericCheckerboardScheduleStep).comp address
  let writeInput := map.fanout (dart.fanout root)
  let bigon := numericBigonUpdateProgram.comp writeInput
  let vertex := numericDegreeTwoUpdateProgram.comp writeInput
  let isBigon := (ofFiniteDomain Kind boolBitEncoding (fun k => decide (k = 1))).comp kind
  exact (selectByBool Cut).comp (isBigon.fanout (bigon.fanout vertex))

/-- Running `numericCheckerboardLocalCutProgram` on `((map,root),address)` returns
    `numericCheckerboardLocalCut map root address`. -/
@[simp] theorem numericCheckerboardLocalCutProgram_run (map : NumericCheckerboardMap) (root : ℕ)
    (address : NumericCheckerboardMoveAddress) :
    numericCheckerboardLocalCutProgram.run ((map,root),address) =
      numericCheckerboardLocalCut map root address := by
  simp [numericCheckerboardLocalCutProgram,numericCheckerboardLocalCut]

/-- Apply a selected cut, composing all its addresses before attaching
the edit to the retained schedule. -/
def numericCheckerboardScheduleAdvance (current : NumericCheckerboardScheduleState)
    (address : NumericCheckerboardMoveAddress) : NumericCheckerboardScheduleState :=
  let map := current.1.2.1
  let localCut := numericCheckerboardLocalCut map current.1.2.2 address
  let origins := current.1.1
  let readOriginal := fun dart => origins[dart]?.getD 0
  let retired := (numericCheckerboardErased map address).map readOriginal
  ((localCut.1.map readOriginal,localCut.2),current.2 ++ [numericCheckerboardEdit address.1 retired])

noncomputable def advanceProgram :
    Program (NumericCheckerboardScheduleState × NumericCheckerboardMoveAddress) NumericCheckerboardScheduleState
      (prodBitEncoding State Address) State := by
  let old := projectFirst State Address
  let address := projectSecond State Address
  let frames := (projectFirst Cut History).comp old
  let history := (projectSecond Cut History).comp old
  let origins := (projectFirst Row Rooted).comp frames
  let rooted := (projectSecond Row Rooted).comp frames
  let map := (projectFirst Map N_numericCheckerboardScheduleStep).comp rooted
  let localCut := numericCheckerboardLocalCutProgram.comp (rooted.fanout address)
  let kept := (projectFirst Row Rooted).comp localCut
  let newRooted := (projectSecond Row Rooted).comp localCut
  let originalKept := gatherDartRowProgram.comp (origins.fanout kept)
  let retired := numericCheckerboardErasedProgram.comp (map.fanout address)
  let originalRetired := gatherDartRowProgram.comp (origins.fanout retired)
  let kind := (projectFirst Kind N_numericCheckerboardScheduleStep).comp address
  let edit := numericCheckerboardEditProgram.comp (kind.fanout originalRetired)
  let newHistory := (appendSingletonFramedList Edit).comp (history.fanout edit)
  exact (originalKept.fanout newRooted).fanout newHistory

@[simp] theorem advanceProgram_run (current : NumericCheckerboardScheduleState)
    (address : NumericCheckerboardMoveAddress) :
    advanceProgram.run (current,address) = numericCheckerboardScheduleAdvance current address := by
  rcases current with ⟨⟨origins,⟨map,root⟩⟩,history⟩
  simp [advanceProgram,numericCheckerboardScheduleAdvance]

noncomputable def applyOptionalAdvance :
    Program (NumericCheckerboardScheduleState × Option NumericCheckerboardMoveAddress)
      NumericCheckerboardScheduleState (prodBitEncoding State Choice) State := by
  let old := projectFirst State Choice
  let chosen := projectSecond State Choice
  let hasMove := (optionIsSome Address).comp chosen
  let address := (optionGetD Address (0,0)).comp chosen
  let next := advanceProgram.comp (old.fanout address)
  exact (selectByBool State).comp (hasMove.fanout (next.fanout old))

theorem applyOptionalAdvance_run (state : NumericCheckerboardScheduleState)
    (chosen : Option NumericCheckerboardMoveAddress) :
    applyOptionalAdvance.run (state,chosen) =
      (match chosen with | none => state | some address => numericCheckerboardScheduleAdvance state address) := by
  cases chosen <;> simp [applyOptionalAdvance,optionGetD_run]

/-- Keep the paired tables, original addresses, and chronological
schedule through one costed selector and update. -/
noncomputable def numericCheckerboardScheduleTickProgram :
    Program (NumericCheckerboardScheduleState × Unit) NumericCheckerboardScheduleState
      (prodBitEncoding State U) State := by
  let state := projectFirst State U
  let frame := (projectFirst Cut History).comp state
  let rooted := (projectSecond Row Rooted).comp frame
  let address := numericCheckerboardMoveSelectorProgram.comp rooted
  exact applyOptionalAdvance.comp (state.fanout address)

/-- One tick of the schedule program performs one move. -/
theorem numericCheckerboardScheduleTickProgram_run (state : NumericCheckerboardScheduleState) (tick : Unit) :
    numericCheckerboardScheduleTickProgram.run (state,tick) =
      match numericCheckerboardMoveSelectorProgram.run state.1.2 with
      | none => state
      | some address => numericCheckerboardScheduleAdvance state address := by
  simp only [numericCheckerboardScheduleTickProgram,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,applyOptionalAdvance_run]

/-- On an empty map, a tick leaves the schedule state unchanged. -/
theorem numericCheckerboardScheduleTickProgram_empty (state : NumericCheckerboardScheduleState)
    (empty : state.1.2.1.1 = []) (tick : Unit) :
    numericCheckerboardScheduleTickProgram.run (state,tick) = state := by
  rw [numericCheckerboardScheduleTickProgram_run]
  have absent : numericCheckerboardMoveSelectorProgram.run state.1.2 = none := by
    apply (numericCheckerboardMoveSelectorProgram_none_iff state.1.2.1 state.1.2.2).mpr
    intro kind dart bound
    rw [empty,List.length_nil] at bound
    exact (Nat.not_lt_zero _ bound).elim
  rw [absent]

end SymPlGH.Source
