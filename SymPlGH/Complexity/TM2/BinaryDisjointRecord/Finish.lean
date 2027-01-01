module

public import SymPlGH.Complexity.TM2.BinaryDisjointRecord.PortField

/-!
# Retained-storage cleanup and final output

The public endpoint must be the literal standard `haltList` configuration.
This module therefore empties all four retained scalar stacks and all five
retained row/table stacks before reversing the complete accumulator onto
the designated public output stack.
-/

@[expose] public section

namespace SymPlGH.Complexity.TM2BinaryDisjointRecord

open Turing
open SymPlGH.Complexity.TM2Run

noncomputable section

/-! ## Local cleanup transitions -/

/-- The machine drops one bit of a retained first-record scalar. -/
theorem step_clearFirstScalar_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (field : ScalarField)
    (bit : Bool) (remaining : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl (.clearFirstScalar field))
          outerState
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                field (bit :: remaining) }
          innerState innerStacks) =
      some
        (cfg
          (.inl (.clearFirstScalar field))
          { outerState with buffer := some bit }
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                field remaining }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, clearFirstScalarStatement,
    storeOuter]
  rw [recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

/-- When a retained scalar is cleared, the machine moves on to the next one. -/
theorem step_clearFirstScalar_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (field : ScalarField)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl (.clearFirstScalar field))
          outerState
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                field [] }
          innerState innerStacks) =
      some
        (cfg (.inl (afterScalarClear field))
          { outerState with buffer := none }
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                field [] }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, clearFirstScalarStatement,
    storeOuter]
  rw [recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

/-- The machine drops one bit of a retained first-record row. -/
theorem step_clearFirstList_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (field : FirstListField)
    (bit : Bool) (remaining : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl (.clearFirstList field))
          outerState
          { contents with
            firstList :=
              Function.update contents.firstList
                field (bit :: remaining) }
          innerState innerStacks) =
      some
        (cfg
          (.inl (.clearFirstList field))
          { outerState with buffer := some bit }
          { contents with
            firstList :=
              Function.update contents.firstList
                field remaining }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, clearFirstListStatement,
    storeOuter]
  rw [recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

/-- When a retained row is cleared, the machine moves on to the next one. -/
theorem step_clearFirstList_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (field : FirstListField)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl (.clearFirstList field))
          outerState
          { contents with
            firstList :=
              Function.update contents.firstList
                field [] }
          innerState innerStacks) =
      some
        (cfg (.inl (afterFirstListClear field))
          { outerState with buffer := none }
          { contents with
            firstList :=
              Function.update contents.firstList
                field [] }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, clearFirstListStatement,
    storeOuter]
  rw [recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

/-! ## Generic cleanup passes -/

/-- The timed run of the machine through its `clearFirstScalar` phase from the given configuration:
    the configuration it reaches and a bound on the number of steps. -/
def clearFirstScalar_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (field : ScalarField)
    (bits : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl (.clearFirstScalar field))
        outerState
        { contents with
          firstScalar :=
            Function.update contents.firstScalar
              field bits }
        innerState innerStacks)
      (some
        (cfg (.inl (afterScalarClear field))
          { outerState with buffer := none }
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                field [] }
          innerState innerStacks))
      (bits.length + 1) := by
  induction bits generalizing outerState with
  | nil =>
      simpa using
        (evalsToInTimeOne machine.step
          (step_clearFirstScalar_nil
            contents outerState field
            innerState innerStacks))
  | cons bit bits induction =>
      have firstStep :=
        evalsToInTimeOne machine.step
          (step_clearFirstScalar_cons
            contents outerState field bit bits
            innerState innerStacks)
      have tailRun :=
        induction
          { outerState with buffer := some bit }
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (bits.length + 1)
          _ _ _ firstStep tailRun
      simpa [Nat.add_assoc] using complete

/-- The timed run of the machine through its `clearFirstList` phase from the given configuration:
    the configuration it reaches and a bound on the number of steps. -/
def clearFirstList_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (field : FirstListField)
    (bits : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl (.clearFirstList field))
        outerState
        { contents with
          firstList :=
            Function.update contents.firstList
              field bits }
        innerState innerStacks)
      (some
        (cfg (.inl (afterFirstListClear field))
          { outerState with buffer := none }
          { contents with
            firstList :=
              Function.update contents.firstList
                field [] }
          innerState innerStacks))
      (bits.length + 1) := by
  induction bits generalizing outerState with
  | nil =>
      simpa using
        (evalsToInTimeOne machine.step
          (step_clearFirstList_nil
            contents outerState field
            innerState innerStacks))
  | cons bit bits induction =>
      have firstStep :=
        evalsToInTimeOne machine.step
          (step_clearFirstList_cons
            contents outerState field bit bits
            innerState innerStacks)
      have tailRun :=
        induction
          { outerState with buffer := some bit }
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (bits.length + 1)
          _ _ _ firstStep tailRun
      simpa [Nat.add_assoc] using complete

/-! ## Canonical progressive cleanup state -/

/-- The scalar stacks after clearing the flag count. -/
def scalarAfterFlag
    (first : RecordWords) :
    ScalarField → List Bool :=
  Function.update (FirstStorage.scalarStacks first)
    .flag_count []

/-- The scalar stacks after also clearing the vertex count. -/
def scalarAfterVertex
    (first : RecordWords) :
    ScalarField → List Bool :=
  Function.update (scalarAfterFlag first)
    .vertexCount []

/-- The scalar stacks after also clearing the boundary count. -/
def scalarAfterBoundary
    (first : RecordWords) :
    ScalarField → List Bool :=
  Function.update (scalarAfterVertex first)
    .boundaryCount []

/-- The scalar stacks after also clearing the circle count. -/
def scalarAfterCircles
    (first : RecordWords) :
    ScalarField → List Bool :=
  Function.update (scalarAfterBoundary first)
    .circles []

/-- Rewriting the vertex-count stack with its stored word leaves the scalar stacks after the flag
    phase unchanged. -/
@[simp]
theorem scalarAfterFlag_restoreVertex
    (first : RecordWords) :
    Function.update (scalarAfterFlag first)
        .vertexCount first.vertexCount.reverse =
      scalarAfterFlag first := by
  funext field
  cases field <;>
    simp [scalarAfterFlag,
      FirstStorage.scalarStacks,
      FirstStorage.scalarWord]

/-- Rewriting the boundary-count stack with its stored word leaves the scalar stacks after the
    vertex phase unchanged. -/
@[simp]
theorem scalarAfterVertex_restoreBoundary
    (first : RecordWords) :
    Function.update (scalarAfterVertex first)
        .boundaryCount first.boundaryCount.reverse =
      scalarAfterVertex first := by
  funext field
  cases field <;>
    simp [scalarAfterVertex, scalarAfterFlag,
      FirstStorage.scalarStacks,
      FirstStorage.scalarWord]

/-- Rewriting the circle-count stack with its stored word leaves the scalar stacks after the
    boundary phase unchanged. -/
@[simp]
theorem scalarAfterBoundary_restoreCircles
    (first : RecordWords) :
    Function.update (scalarAfterBoundary first)
        .circles first.circles.reverse =
      scalarAfterBoundary first := by
  funext field
  cases field <;>
    simp [scalarAfterBoundary, scalarAfterVertex,
      scalarAfterFlag, FirstStorage.scalarStacks,
      FirstStorage.scalarWord]

/-- After clearing all scalars, the scalar stacks are empty. -/
@[simp]
theorem scalarAfterCircles_eq_empty
    (first : RecordWords) :
    scalarAfterCircles first = fun _ => [] := by
  funext field
  cases field <;>
    simp [scalarAfterCircles, scalarAfterBoundary,
      scalarAfterVertex, scalarAfterFlag]

/-- Rewriting the flag-count stack with its stored word leaves the scalar stacks unchanged. -/
@[simp]
theorem scalarStacks_restoreFlag
    (first : RecordWords) :
    Function.update (FirstStorage.scalarStacks first)
        .flag_count first.flag_count.reverse =
      FirstStorage.scalarStacks first := by
  simpa [FirstStorage.scalarWord] using
    (FirstStorage.scalarStacks_update
      first .flag_count)

/-- Clearing the four scalar stacks in turn leaves them all empty. -/
@[simp]
theorem scalarClearSequence_eq_empty
    (first : RecordWords) :
    Function.update
          (Function.update
            (Function.update
              (Function.update
                (FirstStorage.scalarStacks first)
                .flag_count [])
              .vertexCount [])
            .boundaryCount [])
          .circles [] =
      fun _ => [] := by
  simpa only [scalarAfterCircles,
    scalarAfterBoundary, scalarAfterVertex,
    scalarAfterFlag] using
      (scalarAfterCircles_eq_empty first)

/-- The list stacks after clearing the attachment row. -/
def listAfterAttach
    (first : RecordWords) :
    FirstListField → List Bool :=
  Function.update (FirstStorage.listStacks first)
    (.row .attach) []

/-- The list stacks after also clearing the pairing row. -/
def listAfterPairing
    (first : RecordWords) :
    FirstListField → List Bool :=
  Function.update (listAfterAttach first)
    (.row .pairing) []

/-- The list stacks after also clearing the arity row. -/
def listAfterArity
    (first : RecordWords) :
    FirstListField → List Bool :=
  Function.update (listAfterPairing first)
    (.row .arity) []

/-- The list stacks after also clearing the boundary-flag row. -/
def listAfterBoundaryFlag
    (first : RecordWords) :
    FirstListField → List Bool :=
  Function.update (listAfterArity first)
    (.row .boundaryFlag) []

/-- The list stacks after also clearing the port-flag row. -/
def listAfterPort
    (first : RecordWords) :
    FirstListField → List Bool :=
  Function.update (listAfterBoundaryFlag first)
    .portFlag []

/-- Rewriting the pairing stack with its stored word leaves the row stacks after the attachment
    phase unchanged. -/
@[simp]
theorem listAfterAttach_restorePairing
    (first : RecordWords) :
    Function.update (listAfterAttach first)
        (.row .pairing)
        (FirstStorage.listWord
          first (.row .pairing)).reverse =
      listAfterAttach first := by
  funext field
  rcases field with field | _
  · cases field <;>
      simp [listAfterAttach,
        FirstStorage.listStacks]
  · simp [listAfterAttach,
      FirstStorage.listStacks]

/-- Rewriting the arity stack with its stored word leaves the row stacks after the pairing phase
    unchanged. -/
@[simp]
theorem listAfterPairing_restoreArity
    (first : RecordWords) :
    Function.update (listAfterPairing first)
        (.row .arity)
        (FirstStorage.listWord
          first (.row .arity)).reverse =
      listAfterPairing first := by
  funext field
  rcases field with field | _
  · cases field <;>
      simp [listAfterPairing, listAfterAttach,
        FirstStorage.listStacks]
  · simp [listAfterPairing, listAfterAttach,
      FirstStorage.listStacks]

/-- Rewriting the boundary-flag stack with its stored word leaves the row stacks after the arity
    phase unchanged. -/
@[simp]
theorem listAfterArity_restoreBoundaryFlag
    (first : RecordWords) :
    Function.update (listAfterArity first)
        (.row .boundaryFlag)
        (FirstStorage.listWord
          first (.row .boundaryFlag)).reverse =
      listAfterArity first := by
  funext field
  rcases field with field | _
  · cases field <;>
      simp [listAfterArity, listAfterPairing,
        listAfterAttach, FirstStorage.listStacks]
  · simp [listAfterArity, listAfterPairing,
      listAfterAttach, FirstStorage.listStacks]

/-- Rewriting the port stack with its stored word leaves the row stacks after the boundary-flag
    phase unchanged. -/
@[simp]
theorem listAfterBoundaryFlag_restorePort
    (first : RecordWords) :
    Function.update (listAfterBoundaryFlag first)
        .portFlag
        (FirstStorage.listWord
          first .portFlag).reverse =
      listAfterBoundaryFlag first := by
  funext field
  rcases field with field | _
  · cases field <;>
      simp [listAfterBoundaryFlag, listAfterArity,
        listAfterPairing, listAfterAttach]
  · simp [listAfterBoundaryFlag, listAfterArity,
      listAfterPairing, listAfterAttach,
      FirstStorage.listStacks]

/-- After clearing all rows, the row stacks are empty. -/
@[simp]
theorem listAfterPort_eq_empty
    (first : RecordWords) :
    listAfterPort first = fun _ => [] := by
  funext field
  rcases field with field | _
  · cases field <;>
      simp [listAfterPort, listAfterBoundaryFlag,
        listAfterArity, listAfterPairing,
        listAfterAttach]
  · simp [listAfterPort, listAfterBoundaryFlag,
      listAfterArity, listAfterPairing,
      listAfterAttach]

/-- Clearing the five row stacks in turn leaves them all empty. -/
@[simp]
theorem listClearSequence_eq_empty
    (first : RecordWords) :
    Function.update
          (Function.update
            (Function.update
              (Function.update
                (Function.update
                  (FirstStorage.listStacks first)
                  (.row .attach) [])
                (.row .pairing) [])
              (.row .arity) [])
            (.row .boundaryFlag) [])
          .portFlag [] =
      fun _ => [] := by
  simpa only [listAfterPort,
    listAfterBoundaryFlag, listAfterArity,
    listAfterPairing, listAfterAttach] using
      (listAfterPort_eq_empty first)

/-- The step count of clearing the scalar stacks. -/
def scalarCleanupTime
    (first : RecordWords) : ℕ :=
  first.flag_count.length + 1 +
    (first.vertexCount.length + 1) +
    (first.boundaryCount.length + 1) +
    (first.circles.length + 1)

/-- The step count of clearing the list stacks. -/
def listCleanupTime
    (first : RecordWords) : ℕ :=
  (FirstStorage.listWord
      first (.row .attach)).length + 1 +
    ((FirstStorage.listWord
      first (.row .pairing)).length + 1) +
    ((FirstStorage.listWord
      first (.row .arity)).length + 1) +
    ((FirstStorage.listWord
      first (.row .boundaryFlag)).length + 1) +
    ((FirstStorage.listWord
      first .portFlag).length + 1)

set_option backward.proofsInPublic true in
/-- The timed run of the machine through its `clearAllScalars` phase from the given configuration:
    the configuration it reaches and a bound on the number of steps. -/
def clearAllScalars_evalsInTime
    (first : RecordWords)
    (outputReverse : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl
          (.clearFirstScalar .flag_count))
        initialOuterState
        (FirstStorage.contents
          (initialContents []) first
          [] [] outputReverse)
        inner.initialState emptyInnerStacks)
      (some
        (cfg
          (.inl
            (.clearFirstList (.row .attach)))
          { initialOuterState with buffer := none }
          { (FirstStorage.contents
              (initialContents []) first
              [] [] outputReverse) with
            firstScalar := fun _ => [] }
          inner.initialState emptyInnerStacks))
      (scalarCleanupTime first) := by
  let base :=
    FirstStorage.contents
      (initialContents []) first [] [] outputReverse
  have flag :=
    clearFirstScalar_evalsInTime
      base initialOuterState .flag_count
      first.flag_count.reverse
      inner.initialState emptyInnerStacks
  have vertex :=
    clearFirstScalar_evalsInTime
      { base with
        firstScalar := scalarAfterFlag first }
      { initialOuterState with buffer := none }
      .vertexCount first.vertexCount.reverse
      inner.initialState emptyInnerStacks
  simp only [scalarAfterFlag_restoreVertex] at vertex
  have boundary :=
    clearFirstScalar_evalsInTime
      { base with
        firstScalar := scalarAfterVertex first }
      { initialOuterState with buffer := none }
      .boundaryCount first.boundaryCount.reverse
      inner.initialState emptyInnerStacks
  simp only [scalarAfterVertex_restoreBoundary] at boundary
  have circles :=
    clearFirstScalar_evalsInTime
      { base with
        firstScalar := scalarAfterBoundary first }
      { initialOuterState with buffer := none }
      .circles first.circles.reverse
      inner.initialState emptyInnerStacks
  simp only [scalarAfterBoundary_restoreCircles] at circles
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (first.flag_count.reverse.length + 1)
      (first.vertexCount.reverse.length + 1)
      _ _ _
      (by
        simpa [base, FirstStorage.contents,
          FirstStorage.scalarStacks,
          FirstStorage.scalarWord,
          scalarAfterFlag] using flag)
      (by
        simpa [base, scalarAfterFlag,
          scalarAfterVertex,
          afterScalarClear,
          FirstStorage.contents,
          initialContents] using vertex)
  have firstThree :=
    StateTransition.EvalsToInTime.trans
      machine.step
      ((first.flag_count.reverse.length + 1) +
        (first.vertexCount.reverse.length + 1))
      (first.boundaryCount.reverse.length + 1)
      _ _ _
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      (by
        simpa [base, scalarAfterFlag,
          scalarAfterVertex, scalarAfterBoundary,
          afterScalarClear,
          FirstStorage.contents,
          initialContents] using boundary)
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      ((first.flag_count.reverse.length + 1) +
        (first.vertexCount.reverse.length + 1) +
        (first.boundaryCount.reverse.length + 1))
      (first.circles.reverse.length + 1)
      _ _ _
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstThree)
      (by
        simpa [base, scalarAfterFlag,
          scalarAfterVertex, scalarAfterBoundary,
          scalarAfterCircles,
          afterScalarClear,
          FirstStorage.contents,
          initialContents] using circles)
  simpa [base, scalarCleanupTime,
    FirstStorage.contents, initialContents,
    FirstStorage.scalarWord,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

set_option backward.proofsInPublic true in
/-- The timed run of the machine through its `clearAllLists` phase from the given configuration:
    the configuration it reaches and a bound on the number of steps. -/
def clearAllLists_evalsInTime
    (first : RecordWords)
    (outputReverse : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl
          (.clearFirstList (.row .attach)))
        { initialOuterState with buffer := none }
        { (FirstStorage.contents
            (initialContents []) first
            [] [] outputReverse) with
          firstScalar := fun _ => [] }
        inner.initialState emptyInnerStacks)
      (some
        (cfg (.inl .emitOutput)
          { initialOuterState with buffer := none }
          { (initialContents []) with
            outputReverse := outputReverse }
          inner.initialState emptyInnerStacks))
      (listCleanupTime first) := by
  let base :=
    { (FirstStorage.contents
        (initialContents []) first
        [] [] outputReverse) with
      firstScalar := fun _ => [] }
  have attach :=
    clearFirstList_evalsInTime
      base
      { initialOuterState with buffer := none }
      (.row .attach)
      (FirstStorage.listWord
        first (.row .attach)).reverse
      inner.initialState emptyInnerStacks
  have pairing :=
    clearFirstList_evalsInTime
      { base with firstList := listAfterAttach first }
      { initialOuterState with buffer := none }
      (.row .pairing)
      (FirstStorage.listWord
        first (.row .pairing)).reverse
      inner.initialState emptyInnerStacks
  simp only [listAfterAttach_restorePairing] at pairing
  have arity :=
    clearFirstList_evalsInTime
      { base with firstList := listAfterPairing first }
      { initialOuterState with buffer := none }
      (.row .arity)
      (FirstStorage.listWord
        first (.row .arity)).reverse
      inner.initialState emptyInnerStacks
  simp only [listAfterPairing_restoreArity] at arity
  have boundary :=
    clearFirstList_evalsInTime
      { base with
        firstList := listAfterArity first }
      { initialOuterState with buffer := none }
      (.row .boundaryFlag)
      (FirstStorage.listWord
        first (.row .boundaryFlag)).reverse
      inner.initialState emptyInnerStacks
  simp only [listAfterArity_restoreBoundaryFlag] at boundary
  have port :=
    clearFirstList_evalsInTime
      { base with
        firstList := listAfterBoundaryFlag first }
      { initialOuterState with buffer := none }
      .portFlag
      (FirstStorage.listWord
        first .portFlag).reverse
      inner.initialState emptyInnerStacks
  simp only [listAfterBoundaryFlag_restorePort] at port
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step
      ((FirstStorage.listWord
        first (.row .attach)).reverse.length + 1)
      ((FirstStorage.listWord
        first (.row .pairing)).reverse.length + 1)
      _ _ _
      (by
        simpa [base, FirstStorage.contents,
          FirstStorage.listStacks,
          listAfterAttach] using attach)
      (by
        simpa [base, listAfterAttach,
          listAfterPairing,
          afterFirstListClear,
          FirstStorage.contents,
          initialContents] using pairing)
  have firstThree :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (((FirstStorage.listWord
          first (.row .attach)).reverse.length + 1) +
        ((FirstStorage.listWord
          first (.row .pairing)).reverse.length + 1))
      ((FirstStorage.listWord
        first (.row .arity)).reverse.length + 1)
      _ _ _
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      (by
        simpa [base, listAfterAttach,
          listAfterPairing, listAfterArity,
          afterFirstListClear,
          FirstStorage.contents,
          initialContents] using arity)
  have firstFour :=
    StateTransition.EvalsToInTime.trans
      machine.step
      ((((FirstStorage.listWord
          first (.row .attach)).reverse.length + 1) +
        ((FirstStorage.listWord
          first (.row .pairing)).reverse.length + 1)) +
        ((FirstStorage.listWord
          first (.row .arity)).reverse.length + 1))
      ((FirstStorage.listWord
        first (.row .boundaryFlag)).reverse.length + 1)
      _ _ _
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstThree)
      (by
        simpa [base, listAfterAttach,
          listAfterPairing, listAfterArity,
          listAfterBoundaryFlag,
          afterFirstListClear,
          FirstStorage.contents,
          initialContents] using boundary)
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (((((FirstStorage.listWord
          first (.row .attach)).reverse.length + 1) +
        ((FirstStorage.listWord
          first (.row .pairing)).reverse.length + 1)) +
        ((FirstStorage.listWord
          first (.row .arity)).reverse.length + 1)) +
        ((FirstStorage.listWord
          first (.row .boundaryFlag)).reverse.length + 1))
      ((FirstStorage.listWord
        first .portFlag).reverse.length + 1)
      _ _ _
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstFour)
      (by
        simpa [base, listAfterAttach,
          listAfterPairing, listAfterArity,
          listAfterBoundaryFlag, listAfterPort,
          afterFirstListClear,
          FirstStorage.contents,
          initialContents] using port)
  simpa [base, listCleanupTime,
    FirstStorage.contents, initialContents,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

/-! ## Final output reversal -/

/-- The machine emits one output bit. -/
theorem step_emitOutput_cons
    (outerState : OuterState)
    (bit : Bool)
    (remaining output : List Bool) :
    machine.step
        (cfg (.inl .emitOutput)
          outerState
          { (initialContents []) with
            outputReverse := bit :: remaining
            output := output }
          inner.initialState emptyInnerStacks) =
      some
        (cfg (.inl .emitOutput)
          { outerState with buffer := some bit }
          { (initialContents []) with
            outputReverse := remaining
            output := bit :: output }
          inner.initialState emptyInnerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, emitOutputStatement,
    storeOuter]
  rw [recordStacks_update_outer,
    recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

/-- When the output is emitted, the machine halts. -/
theorem step_emitOutput_nil
    (outerState : OuterState)
    (output : List Bool) :
    machine.step
        (cfg (.inl .emitOutput)
          outerState
          { (initialContents []) with
            outputReverse := []
            output := output }
          inner.initialState emptyInnerStacks) =
      some (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, machine, cfg,
    TM2Subroutine.program, outerProgram,
    emitOutputStatement, storeOuter,
    resetControls, initialContents]
  rw [recordStacks_update_outer]
  congr 2
  funext stack
  rcases stack with stack | stack
  · cases stack <;> rfl
  · simp [emptyInnerStacks]

set_option backward.proofsInPublic true in
/-- The timed run of the machine through its `emitOutput` phase from the given configuration: the
    configuration it reaches and a bound on the number of steps. -/
def emitOutput_evalsInTime
    (outerState : OuterState)
    (stored output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .emitOutput)
        outerState
        { (initialContents []) with
          outputReverse := stored
          output := output }
        inner.initialState emptyInnerStacks)
      (some
        (Turing.haltList machine
          (stored.reverse ++ output)))
      (stored.length + 1) := by
  induction stored generalizing outerState output with
  | nil =>
      simpa using
        (evalsToInTimeOne machine.step
          (step_emitOutput_nil outerState output))
  | cons bit stored induction =>
      have firstStep :=
        evalsToInTimeOne machine.step
          (step_emitOutput_cons outerState bit
            stored output)
      have tailRun :=
        induction
          { outerState with buffer := some bit }
          (bit :: output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          _ _ _ firstStep
          (by
            simpa [List.reverse_cons,
              List.append_assoc] using tailRun)
      simpa [Nat.add_assoc] using complete

/-- The step count of the final cleanup and output. -/
def finishTime
    (first : RecordWords)
    (stored : List Bool) : ℕ :=
  scalarCleanupTime first +
    listCleanupTime first +
    (stored.length + 1)

set_option backward.proofsInPublic true in
/-- The timed run of the machine from the first scalar-clearing label, with the first record
    stored, to the halting configuration with output `stored.reverse`, within `finishTime first
    stored` steps. -/
def finish_evalsInTime
    (first : RecordWords)
    (stored : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl
          (.clearFirstScalar .flag_count))
        initialOuterState
        (FirstStorage.contents
          (initialContents []) first
          [] [] stored)
        inner.initialState emptyInnerStacks)
      (some
        (Turing.haltList machine stored.reverse))
      (finishTime first stored) := by
  have scalars :=
    clearAllScalars_evalsInTime first stored
  have lists :=
    clearAllLists_evalsInTime first stored
  have output :=
    emitOutput_evalsInTime
      { initialOuterState with buffer := none }
      stored []
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (scalarCleanupTime first)
      (listCleanupTime first)
      _ _ _ scalars lists
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (scalarCleanupTime first +
        listCleanupTime first)
      (stored.length + 1)
      _ _ _
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      (by simpa [initialContents] using output)
  simpa [finishTime, Nat.add_comm,
    Nat.add_left_comm, Nat.add_assoc] using complete

end

end SymPlGH.Complexity.TM2BinaryDisjointRecord
