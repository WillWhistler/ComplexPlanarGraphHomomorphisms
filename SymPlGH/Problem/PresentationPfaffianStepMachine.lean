module

public import SymPlGH.Problem.PresentationPfaffianSwapMachine

/-!
# One complete fixed-field Pfaffian elimination step

A state contains the current physical matrix and a field accumulator.
An empty matrix is terminal. Otherwise the first row is scanned, the
chosen pivot is moved to column one, and a complete skew Schur update
removes the pivot pair. The accumulator receives the signed pivot entry.
If no pivot exists, it becomes zero. This file gives a standard TM2
program for the complete state transition, independently of any bound on
repeated intermediate matrices.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev PresentationPfaffianStepMachine.N := natBitEncoding
open PresentationPfaffianStepMachine
noncomputable abbrev PresentationPfaffianStepMachine.matrixEncoding {d : ℕ}
    (P : Presentation d) :=
  presentationNumericMatrixEncoding P
noncomputable abbrev PresentationPfaffianStepMachine.stateEncoding {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding (matrixEncoding P) P.bitEncoding

/-- Total list-state transition for one signed skew Pfaffian pivot. -/
noncomputable def presentationNumericPfaffianStep
    {d : ℕ} (P : Presentation d)
    (state : List (List P.K) × P.K) :
    List (List P.K) × P.K :=
  let matrix := state.1
  let accumulator := state.2
  if matrix.length = 0 then state
  else
    let firstRow := matrix[0]?.getD []
    let pivot := presentationNumericFirstPivotColumn P firstRow
    if pivot = 0 then ([], 0)
    else
      let swapped := presentationNumericSwapMatrix P matrix pivot
      let pivotEntry := presentationNumericMatrixEntry P swapped 0 1
      let product := accumulator * pivotEntry
      let signed := if pivot = 1 then product else -product
      (presentationNumericPfaffianSchurMatrix P swapped,
        signed)

/-- A standard TM2 transition using only the fixed-Presentation arithmetic
clients and physically framed matrix clients. -/
noncomputable def presentationNumericPfaffianStepProgram
    {d : ℕ} (P : Presentation d) :
    Program (List (List P.K) × P.K)
      (List (List P.K) × P.K)
      (stateEncoding P) (stateEncoding P) := by
  let inputEncoding := stateEncoding P
  let matrix : Program _ _ inputEncoding (matrixEncoding P) :=
    projectFirst (matrixEncoding P) P.bitEncoding
  let accumulator : Program _ _ inputEncoding P.bitEncoding :=
    projectSecond (matrixEncoding P) P.bitEncoding
  let rowEncoding := listBitEncoding P.bitEncoding
  let rowZero :=
    (selectFramedListGetD rowEncoding []).comp
      ((constant inputEncoding N 0).fanout matrix)
  let pivot :=
    (presentationNumericFirstPivotColumnProgram P).comp
      rowZero
  let swapped :=
    (presentationNumericSwapMatrixProgram P).comp
      (matrix.fanout pivot)
  let pivotEntry :=
    (presentationNumericMatrixEntryProgram P).comp
      (swapped.fanout
        ((constant inputEncoding N 0).fanout
          (constant inputEncoding N 1)))
  let product := P.multiplicationProgram.comp
    (accumulator.fanout pivotEntry)
  let signTest := equal.comp
    (pivot.fanout (constant inputEncoding N 1))
  let signed :=
    (selectByBool P.bitEncoding).comp
      (signTest.fanout
        (product.fanout
          (P.negationProgram.comp product)))
  let tail :=
    (presentationNumericPfaffianSchurMatrixProgram P).comp
      swapped
  let success := tail.fanout signed
  let failed : Program _ _ inputEncoding (stateEncoding P) :=
    constant inputEncoding (stateEncoding P) ([], 0)
  let found := lessThan.comp
    ((constant inputEncoding N 0).fanout pivot)
  let nonemptyStep :=
    (selectByBool (stateEncoding P)).comp
      (found.fanout (success.fanout failed))
  let rowCount :=
    (lengthFramedList rowEncoding).comp matrix
  let empty := equal.comp
    (rowCount.fanout (constant inputEncoding N 0))
  exact ((selectByBool (stateEncoding P)).comp
    (empty.fanout
      ((Program.identity inputEncoding).fanout
        nonemptyStep))).transport
      (presentationNumericPfaffianStep P)
      (by
        rintro ⟨M, a⟩
        simp [presentationNumericPfaffianStep,
          matrix, accumulator, rowZero, pivot,
          swapped, pivotEntry, product, signTest,
          signed, tail, success, failed, found,
          nonemptyStep, rowCount, empty]
        by_cases hM : M = []
        · simp [hM]
        · simp [hM]
          by_cases hpivot :
            presentationNumericFirstPivotColumn P
              (M[0]?.getD []) = 0
          · simp [hpivot]
          · have hpos : 0 <
                presentationNumericFirstPivotColumn P
                  (M[0]?.getD []) := by omega
            simp [hpivot, hpos])

/-- Running `presentationNumericPfaffianStepProgram` on `state` returns
    `presentationNumericPfaffianStep P state`. -/
@[simp] theorem presentationNumericPfaffianStepProgram_run
    {d : ℕ} (P : Presentation d)
    (state : List (List P.K) × P.K) :
    (presentationNumericPfaffianStepProgram P).run state =
      presentationNumericPfaffianStep P state :=
  rfl

end SymPlGH.Problem
