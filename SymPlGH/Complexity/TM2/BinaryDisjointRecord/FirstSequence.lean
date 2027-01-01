module

public import SymPlGH.Complexity.TM2.BinaryDisjointRecord.FirstStorage

/-!
# Complete first-record retention

This module composes the public product parser with all nine first-record
retention phases.  The resulting endpoint is the canonical
`FirstStorage.contents` invariant consumed by the second-record router.

Intermediate stack families are named explicitly.  This makes it easy to
audit that each field is initially empty, written exactly once, and never
altered by a later first-record phase.
-/

@[expose] public section

namespace SymPlGH.Complexity.TM2BinaryDisjointRecord

open Turing

noncomputable section

namespace FirstParse

/-! ## Progressive scalar storage -/

/-- The empty scalar stacks. -/
def scalar0 : ScalarField → List Bool :=
  fun _ => []

/-- The initial scalar stacks are empty. -/
@[simp]
theorem scalar0_eq_empty :
    scalar0 = fun _ => [] :=
  rfl

/-- The scalar stacks holding the flag count of the record. -/
def scalar1 (record : RecordWords) :
    ScalarField → List Bool :=
  Function.update scalar0 .flag_count
    record.flag_count.reverse

/-- The scalar stacks holding the flag and vertex counts. -/
def scalar2 (record : RecordWords) :
    ScalarField → List Bool :=
  Function.update (scalar1 record) .vertexCount
    record.vertexCount.reverse

/-- The scalar stacks holding the flag, vertex and boundary counts. -/
def scalar3 (record : RecordWords) :
    ScalarField → List Bool :=
  Function.update (scalar2 record) .boundaryCount
    record.boundaryCount.reverse

/-- The scalar stacks holding all four scalar fields of the record. -/
def scalar4 (record : RecordWords) :
    ScalarField → List Bool :=
  Function.update (scalar3 record) .circles
    record.circles.reverse

/-- Emptying the flag-count stack leaves the initial scalar stacks unchanged. -/
@[simp]
theorem scalar0_prepare :
    Function.update scalar0 .flag_count [] =
      scalar0 := by
  rw [show [] = scalar0 .flag_count by rfl,
    Function.update_eq_self]

/-- Emptying the vertex-count stack leaves the scalar stacks after the first phase unchanged. -/
@[simp]
theorem scalar1_prepare (record : RecordWords) :
    Function.update (scalar1 record)
        .vertexCount [] =
      scalar1 record := by
  rw [show [] = scalar1 record .vertexCount by
    simp [scalar1]]
  rw [Function.update_eq_self]

/-- Emptying the boundary-count stack leaves the scalar stacks after the second phase unchanged. -/
@[simp]
theorem scalar2_prepare (record : RecordWords) :
    Function.update (scalar2 record)
        .boundaryCount [] =
      scalar2 record := by
  rw [show [] = scalar2 record .boundaryCount by
    simp [scalar2, scalar1]]
  rw [Function.update_eq_self]

/-- Emptying the circle-count stack leaves the scalar stacks after the third phase unchanged. -/
@[simp]
theorem scalar3_prepare (record : RecordWords) :
    Function.update (scalar3 record)
        .circles [] =
      scalar3 record := by
  rw [show [] = scalar3 record .circles by
    simp [scalar3, scalar2, scalar1]]
  rw [Function.update_eq_self]

/-- Storing the reversed flag count gives the scalar stacks after the first phase. -/
theorem scalar0_store (record : RecordWords) :
    Function.update scalar0 .flag_count
        record.flag_count.reverse =
      scalar1 record :=
  rfl

/-- Storing the reversed vertex count gives the scalar stacks after the second phase. -/
theorem scalar1_store (record : RecordWords) :
    Function.update (scalar1 record) .vertexCount
        record.vertexCount.reverse =
      scalar2 record :=
  rfl

/-- Storing the reversed boundary count gives the scalar stacks after the third phase. -/
theorem scalar2_store (record : RecordWords) :
    Function.update (scalar2 record) .boundaryCount
        record.boundaryCount.reverse =
      scalar3 record :=
  rfl

/-- Storing the reversed circle count gives the scalar stacks after the fourth phase. -/
theorem scalar3_store (record : RecordWords) :
    Function.update (scalar3 record) .circles
        record.circles.reverse =
      scalar4 record :=
  rfl

/-- The scalar stacks after the fourth phase are the first-record scalar storage. -/
@[simp]
theorem scalar4_eq_storage
    (record : RecordWords) :
    scalar4 record =
      FirstStorage.scalarStacks record := by
  funext field
  cases field <;>
    simp [scalar4, scalar3, scalar2, scalar1,
      FirstStorage.scalarStacks,
      FirstStorage.scalarWord]

/-! ## Progressive row/table storage -/

/-- The empty list stacks. -/
def list0 : FirstListField → List Bool :=
  fun _ => []

/-- The initial row stacks are empty. -/
@[simp]
theorem list0_eq_empty :
    list0 = fun _ => [] :=
  rfl

/-- The list stacks holding the attachment row. -/
def list1 (record : RecordWords) :
    FirstListField → List Bool :=
  Function.update list0 (.row .attach)
    (RecordWords.rowEncoding.encode
      record.attach).reverse

/-- The list stacks holding the attachment and pairing rows. -/
def list2 (record : RecordWords) :
    FirstListField → List Bool :=
  Function.update (list1 record) (.row .pairing)
    (RecordWords.rowEncoding.encode
      record.pairing).reverse

/-- The list stacks holding the attachment, pairing and arity rows. -/
def list3 (record : RecordWords) :
    FirstListField → List Bool :=
  Function.update (list2 record) (.row .arity)
    (RecordWords.rowEncoding.encode
      record.arity).reverse

/-- The list stacks holding the four rows of the record. -/
def list4 (record : RecordWords) :
    FirstListField → List Bool :=
  Function.update (list3 record)
    (.row .boundaryFlag)
    (RecordWords.rowEncoding.encode
      record.boundaryFlag).reverse

/-- The list stacks holding the four rows and the port table of the record. -/
def list5 (record : RecordWords) :
    FirstListField → List Bool :=
  Function.update (list4 record) .portFlag
    (RecordWords.tailEncoding record).reverse

/-- Emptying the attachment stack leaves the initial row stacks unchanged. -/
@[simp]
theorem list0_prepare :
    Function.update list0 (.row .attach) [] =
      list0 := by
  rw [show [] = list0 (.row .attach) by rfl,
    Function.update_eq_self]

/-- Emptying the pairing stack leaves the row stacks after the first phase unchanged. -/
@[simp]
theorem list1_prepare (record : RecordWords) :
    Function.update (list1 record)
        (.row .pairing) [] =
      list1 record := by
  rw [show [] = list1 record (.row .pairing) by
    simp [list1]]
  rw [Function.update_eq_self]

/-- Emptying the arity stack leaves the row stacks after the second phase unchanged. -/
@[simp]
theorem list2_prepare (record : RecordWords) :
    Function.update (list2 record)
        (.row .arity) [] =
      list2 record := by
  rw [show [] = list2 record (.row .arity) by
    simp [list2, list1]]
  rw [Function.update_eq_self]

/-- Emptying the boundary-flag stack leaves the row stacks after the third phase unchanged. -/
@[simp]
theorem list3_prepare (record : RecordWords) :
    Function.update (list3 record)
        (.row .boundaryFlag) [] =
      list3 record := by
  rw [show [] =
      list3 record (.row .boundaryFlag) by
    simp [list3, list2, list1]]
  rw [Function.update_eq_self]

/-- Emptying the port stack leaves the row stacks after the fourth phase unchanged. -/
@[simp]
theorem list4_prepare (record : RecordWords) :
    Function.update (list4 record) .portFlag [] =
      list4 record := by
  rw [show [] = list4 record .portFlag by
    simp [list4, list3, list2, list1]]
  rw [Function.update_eq_self]

/-- Storing the reversed attachment row gives the row stacks after the first phase. -/
theorem list0_store (record : RecordWords) :
    Function.update list0 (.row .attach)
        (RecordWords.rowEncoding.encode
          record.attach).reverse =
      list1 record :=
  rfl

/-- Storing the reversed pairing row gives the row stacks after the second phase. -/
theorem list1_store (record : RecordWords) :
    Function.update (list1 record) (.row .pairing)
        (RecordWords.rowEncoding.encode
          record.pairing).reverse =
      list2 record :=
  rfl

/-- Storing the reversed arity row gives the row stacks after the third phase. -/
theorem list2_store (record : RecordWords) :
    Function.update (list2 record) (.row .arity)
        (RecordWords.rowEncoding.encode
          record.arity).reverse =
      list3 record :=
  rfl

/-- Storing the reversed boundary-flag row gives the row stacks after the fourth phase. -/
theorem list3_store (record : RecordWords) :
    Function.update (list3 record)
        (.row .boundaryFlag)
        (RecordWords.rowEncoding.encode
          record.boundaryFlag).reverse =
      list4 record :=
  rfl

/-- Storing the reversed port tail gives the row stacks after the fifth phase. -/
theorem list4_store (record : RecordWords) :
    Function.update (list4 record) .portFlag
        (RecordWords.tailEncoding record).reverse =
      list5 record :=
  rfl

/-- The row stacks after the fifth phase are the first-record row storage. -/
@[simp]
theorem list5_eq_storage
    (record : RecordWords) :
    list5 record =
      FirstStorage.listStacks record := by
  funext field
  cases field with
  | row field =>
      cases field <;>
        simp [list5, list4, list3, list2,
          list1, FirstStorage.listStacks,
          FirstStorage.listWord, FirstStorage.row]
  | portFlag =>
      simp [list5, list4, list3, list2,
        list1, FirstStorage.listStacks,
        FirstStorage.listWord]

/-! ## Stable parser contents -/

/-- Caller contents during first-record parsing. -/
def contents
    (base : OuterContents)
    (publicInput firstInput : List Bool)
    (scalars : ScalarField → List Bool)
    (lists : FirstListField → List Bool) :
    OuterContents :=
  { base with
    input := publicInput
    firstComponentReverse := []
    firstComponent := firstInput
    firstScalar := scalars
    firstList := lists
    retainScratch := []
    fieldReverse := [] }

end FirstParse

/-! ## Four scalar retention passes -/

/-- Exact first-record scalar-retention budget. -/
def firstScalarSequenceTime
    (record : RecordWords) : ℕ :=
  (2 * record.flag_count.length + 5) +
    (2 * record.vertexCount.length + 5) +
    (2 * record.boundaryCount.length + 5) +
    (2 * record.circles.length + 5)

set_option backward.proofsInPublic true in
/-- Retain all four first-record scalar words. -/
def firstScalarSequence_evalsInTime
    (base : OuterContents)
    (outerState : OuterState)
    (first : RecordWords)
    (publicInput : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl
          (.readFirstScalar
            .flag_count .token))
        outerState
        (FirstParse.contents base publicInput
          (FirstStorage.scalarPrefix first ++
            FirstStorage.rowTableSuffix first)
          FirstParse.scalar0 FirstParse.list0)
        inner.initialState emptyInnerStacks)
      (some
        (cfg (.inl (.readFirstRow .attach))
          { outerState with buffer := some false }
          (FirstParse.contents base publicInput
            (FirstStorage.rowTableSuffix first)
            (FirstParse.scalar4 first)
            FirstParse.list0)
          inner.initialState emptyInnerStacks))
      (firstScalarSequenceTime first) := by
  have flag :=
    firstScalarField_evalsInTime
      (FirstParse.contents base publicInput []
        FirstParse.scalar0 FirstParse.list0)
      outerState .flag_count first.flag_count
      (RecordWords.fieldFrame [first.vertexCount] ++
        RecordWords.fieldFrame [first.boundaryCount] ++
        RecordWords.fieldFrame [first.circles] ++
        FirstStorage.rowTableSuffix first)
      [] inner.initialState emptyInnerStacks
  have vertex :=
    firstScalarField_evalsInTime
      (FirstParse.contents base publicInput []
        (FirstParse.scalar1 first) FirstParse.list0)
      { outerState with buffer := some false }
      .vertexCount first.vertexCount
      (RecordWords.fieldFrame [first.boundaryCount] ++
        RecordWords.fieldFrame [first.circles] ++
        FirstStorage.rowTableSuffix first)
      [] inner.initialState emptyInnerStacks
  have boundary :=
    firstScalarField_evalsInTime
      (FirstParse.contents base publicInput []
        (FirstParse.scalar2 first) FirstParse.list0)
      { outerState with buffer := some false }
      .boundaryCount first.boundaryCount
      (RecordWords.fieldFrame [first.circles] ++
        FirstStorage.rowTableSuffix first)
      [] inner.initialState emptyInnerStacks
  have circles :=
    firstScalarField_evalsInTime
      (FirstParse.contents base publicInput []
        (FirstParse.scalar3 first) FirstParse.list0)
      { outerState with buffer := some false }
      .circles first.circles
      (FirstStorage.rowTableSuffix first)
      [] inner.initialState emptyInnerStacks
  simp only [FirstParse.contents,
    FirstParse.scalar0_prepare,
    List.append_nil,
    FirstParse.scalar0_store] at flag
  simp only [FirstParse.contents,
    FirstParse.scalar1_prepare,
    List.append_nil,
    FirstParse.scalar1_store] at vertex
  simp only [FirstParse.contents,
    FirstParse.scalar2_prepare,
    List.append_nil,
    FirstParse.scalar2_store] at boundary
  simp only [FirstParse.contents,
    FirstParse.scalar3_prepare,
    List.append_nil,
    FirstParse.scalar3_store] at circles
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (2 * first.flag_count.length + 5)
      (2 * first.vertexCount.length + 5)
      _ _ _
      (by
        simpa [FirstParse.contents,
          FirstStorage.scalarPrefix,
          afterFirstScalar,
          List.append_assoc] using flag)
      (by
        simpa [FirstParse.contents,
          afterFirstScalar] using vertex)
  have firstThree :=
    StateTransition.EvalsToInTime.trans
      machine.step
      ((2 * first.flag_count.length + 5) +
        (2 * first.vertexCount.length + 5))
      (2 * first.boundaryCount.length + 5)
      _ _ _
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      (by
        simpa [FirstParse.contents,
          afterFirstScalar] using boundary)
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      ((2 * first.flag_count.length + 5) +
        (2 * first.vertexCount.length + 5) +
        (2 * first.boundaryCount.length + 5))
      (2 * first.circles.length + 5)
      _ _ _
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstThree)
      (by
        simpa [FirstParse.contents,
          afterFirstScalar] using circles)
  simpa [firstScalarSequenceTime,
    FirstParse.contents,
    FirstStorage.scalarPrefix,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

/-! ## Four fixed-row retention passes -/

/-- Exact first-record fixed-row retention budget. -/
def firstRowSequenceTime
    (record : RecordWords) : ℕ :=
  (RecordWords.rowEncoding.size record.attach + 1) +
    (RecordWords.rowEncoding.size record.pairing + 1) +
    (RecordWords.rowEncoding.size record.arity + 1) +
    (RecordWords.rowEncoding.size
      record.boundaryFlag + 1)

set_option backward.proofsInPublic true in
/-- Retain all four complete first-record fixed-row encodings. -/
def firstRowSequence_evalsInTime
    (base : OuterContents)
    (outerState : OuterState)
    (first : RecordWords)
    (publicInput : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl (.readFirstRow .attach))
        outerState
        (FirstParse.contents base publicInput
          (FirstStorage.rowTableSuffix first)
          (FirstParse.scalar4 first)
          FirstParse.list0)
        inner.initialState emptyInnerStacks)
      (some
        (cfg (.inl .readFirstPort)
          { outerState with buffer := some false }
          (FirstParse.contents base publicInput
            (RecordWords.tailEncoding first)
            (FirstParse.scalar4 first)
            (FirstParse.list4 first))
          inner.initialState emptyInnerStacks))
      (firstRowSequenceTime first) := by
  have attach :=
    firstCanonicalRow_evalsInTime
      (FirstParse.contents base publicInput []
        (FirstParse.scalar4 first)
        FirstParse.list0)
      outerState .attach first.attach
      (RecordWords.fieldFrame first.pairing ++
        RecordWords.fieldFrame first.arity ++
        RecordWords.fieldFrame first.boundaryFlag ++
        RecordWords.tailEncoding first)
      [] inner.initialState emptyInnerStacks
  have pairing :=
    firstCanonicalRow_evalsInTime
      (FirstParse.contents base publicInput []
        (FirstParse.scalar4 first)
        (FirstParse.list1 first))
      { outerState with buffer := some false }
      .pairing first.pairing
      (RecordWords.fieldFrame first.arity ++
        RecordWords.fieldFrame first.boundaryFlag ++
        RecordWords.tailEncoding first)
      [] inner.initialState emptyInnerStacks
  have arity :=
    firstCanonicalRow_evalsInTime
      (FirstParse.contents base publicInput []
        (FirstParse.scalar4 first)
        (FirstParse.list2 first))
      { outerState with buffer := some false }
      .arity first.arity
      (RecordWords.fieldFrame first.boundaryFlag ++
        RecordWords.tailEncoding first)
      [] inner.initialState emptyInnerStacks
  have boundary :=
    firstCanonicalRow_evalsInTime
      (FirstParse.contents base publicInput []
        (FirstParse.scalar4 first)
        (FirstParse.list3 first))
      { outerState with buffer := some false }
      .boundaryFlag first.boundaryFlag
      (RecordWords.tailEncoding first)
      [] inner.initialState emptyInnerStacks
  simp only [FirstParse.contents,
    FirstParse.list0_prepare, List.append_nil,
    FirstParse.list0_store] at attach
  simp only [FirstParse.contents,
    FirstParse.list1_prepare, List.append_nil,
    FirstParse.list1_store] at pairing
  simp only [FirstParse.contents,
    FirstParse.list2_prepare, List.append_nil,
    FirstParse.list2_store] at arity
  simp only [FirstParse.contents,
    FirstParse.list3_prepare, List.append_nil,
    FirstParse.list3_store] at boundary
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (RecordWords.rowEncoding.size first.attach + 1)
      (RecordWords.rowEncoding.size first.pairing + 1)
      _ _ _
      (by
        simpa [FirstParse.contents,
          FirstStorage.rowTableSuffix,
          afterFirstRow,
          List.append_assoc] using attach)
      (by
        simpa [FirstParse.contents,
          afterFirstRow] using pairing)
  have firstThree :=
    StateTransition.EvalsToInTime.trans
      machine.step
      ((RecordWords.rowEncoding.size first.attach + 1) +
        (RecordWords.rowEncoding.size first.pairing + 1))
      (RecordWords.rowEncoding.size first.arity + 1)
      _ _ _
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      (by
        simpa [FirstParse.contents,
          afterFirstRow] using arity)
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      ((RecordWords.rowEncoding.size first.attach + 1) +
        (RecordWords.rowEncoding.size first.pairing + 1) +
        (RecordWords.rowEncoding.size first.arity + 1))
      (RecordWords.rowEncoding.size
        first.boundaryFlag + 1)
      _ _ _
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstThree)
      (by
        simpa [FirstParse.contents,
          afterFirstRow] using boundary)
  simpa [firstRowSequenceTime,
    FirstParse.contents,
    FirstStorage.rowTableSuffix,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

/-! ## Variable port tail and complete first component -/

/-- Retain the complete first-record port-table encoding. -/
def firstPortTable_evalsInTime
    (base : OuterContents)
    (outerState : OuterState)
    (first : RecordWords)
    (publicInput : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .readFirstPort)
        outerState
        (FirstParse.contents base publicInput
          (RecordWords.tailEncoding first)
          (FirstParse.scalar4 first)
          (FirstParse.list4 first))
        inner.initialState emptyInnerStacks)
      (some
        (cfg
          (.inl
            (.readSecondScalar
              .flag_count .token))
          { outerState with buffer := none }
          (FirstStorage.contents base first
            publicInput [] base.outputReverse)
          inner.initialState emptyInnerStacks))
      ((RecordWords.tailEncoding first).length + 1) := by
  have port :=
    firstPort_evalsInTime
      (FirstParse.contents base publicInput []
        (FirstParse.scalar4 first)
        (FirstParse.list4 first))
      outerState (RecordWords.tailEncoding first) []
      inner.initialState emptyInnerStacks
  simp only [FirstParse.contents,
    FirstParse.list4_prepare, List.append_nil,
    FirstParse.list4_store] at port
  simpa [FirstParse.contents,
    FirstStorage.contents] using port

/-- Exact first-component retention budget after product splitting. -/
def firstRetentionTime
    (record : RecordWords) : ℕ :=
  firstScalarSequenceTime record +
    firstRowSequenceTime record +
    ((RecordWords.tailEncoding record).length + 1)

set_option backward.proofsInPublic true in
/-- Retain every first-record field and arrive at the canonical stable
second-record boundary. -/
def firstRetention_evalsInTime
    (base : OuterContents)
    (outerState : OuterState)
    (first : RecordWords)
    (publicInput : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl
          (.readFirstScalar
            .flag_count .token))
        outerState
        (FirstParse.contents base publicInput
          (RecordWords.componentWord first)
          FirstParse.scalar0 FirstParse.list0)
        inner.initialState emptyInnerStacks)
      (some
        (cfg
          (.inl
            (.readSecondScalar
              .flag_count .token))
          { outerState with buffer := none }
          (FirstStorage.contents base first
            publicInput [] base.outputReverse)
          inner.initialState emptyInnerStacks))
      (firstRetentionTime first) := by
  have scalars :=
    firstScalarSequence_evalsInTime
      base outerState first publicInput
  have rows :=
    firstRowSequence_evalsInTime
      base { outerState with buffer := some false }
      first publicInput
  have port :=
    firstPortTable_evalsInTime
      base { outerState with buffer := some false }
      first publicInput
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (firstScalarSequenceTime first)
      (firstRowSequenceTime first)
      _ _ _
      (by
        simpa [FirstStorage.componentWord_eq_scalarPrefix_append]
          using scalars)
      (by simpa using rows)
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (firstScalarSequenceTime first +
        firstRowSequenceTime first)
      ((RecordWords.tailEncoding first).length + 1)
      _ _ _
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      (by simpa using port)
  simpa [firstRetentionTime,
    FirstStorage.componentWord_eq_scalarPrefix_append,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

/-! ## Public product through canonical storage -/

/-- Exact budget from the public product boundary through complete
first-record retention. -/
def publicFirstTime
    (record : RecordWords) : ℕ :=
  (3 * (RecordWords.componentWord record).length + 2) +
    firstRetentionTime record

set_option backward.proofsInPublic true in
/-- Parse the public pair product and retain the complete first component,
leaving the second component byte-for-byte on the public input stack. -/
def publicFirst_evalsInTime
    (base : OuterContents)
    (outerState : OuterState)
    (first second : RecordWords) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .splitFirstToken)
        outerState
        (FirstParse.contents base
          (productFirstFrame
              (RecordWords.componentWord first) ++
            RecordWords.componentWord second)
          [] FirstParse.scalar0 FirstParse.list0)
        inner.initialState emptyInnerStacks)
      (some
        (cfg
          (.inl
            (.readSecondScalar
              .flag_count .token))
          { outerState with buffer := none }
          (FirstStorage.contents base first
            (RecordWords.componentWord second)
            [] base.outputReverse)
          inner.initialState emptyInnerStacks))
      (publicFirstTime first) := by
  have product :=
    splitProduct_evalsInTime
      (FirstParse.contents base [] []
        FirstParse.scalar0 FirstParse.list0)
      outerState
      (RecordWords.componentWord first)
      (RecordWords.componentWord second)
      inner.initialState emptyInnerStacks
  have retain :=
    firstRetention_evalsInTime
      base { outerState with buffer := none }
      first (RecordWords.componentWord second)
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (3 * (RecordWords.componentWord first).length + 2)
      (firstRetentionTime first)
      _ _ _
      (by
        simpa [FirstParse.contents] using product)
      (by simpa [FirstParse.contents] using retain)
  simpa [publicFirstTime,
    FirstParse.contents,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

/-- Standard public input specialised to two canonical raw-word records. -/
def standardPublicFirst_evalsInTime
    (first second : RecordWords) :
    StateTransition.EvalsToInTime
      machine.step
      (Turing.initList machine
        (inputEncoding.encode (first, second)))
      (some
        (cfg
          (.inl
            (.readSecondScalar
              .flag_count .token))
          initialOuterState
          (FirstStorage.contents
            (initialContents [])
            first
            (RecordWords.componentWord second)
            [] [])
          inner.initialState emptyInnerStacks))
      (publicFirstTime first) := by
  rw [initList_eq_cfg]
  simpa [inputEncoding,
    RecordWords.inputEncoding_encode,
    FirstParse.contents, FirstParse.scalar0,
    FirstParse.list0, initialContents,
    initialOuterState] using
    publicFirst_evalsInTime
      (initialContents [])
      initialOuterState first second

end

end SymPlGH.Complexity.TM2BinaryDisjointRecord
