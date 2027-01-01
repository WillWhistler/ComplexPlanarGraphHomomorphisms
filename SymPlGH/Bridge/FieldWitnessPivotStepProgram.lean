module

public import SymPlGH.Bridge.FieldWeightedRowScaleProgram
public import SymPlGH.Statement.FieldPivotCancelProgram
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# One costed witnessed pivot step

A numeric pivot row consists of a pivot index, its field vector, and
its weighted genuine-sample witness. The machine subtracts the pivot
multiple from the current vector and appends the same multiple of the
stored sample weights to an accumulator. It uses only standard
fixed-field and framed-list TM2 components. A global size invariant
is needed before iterating this step over a variable-length row list.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

noncomputable abbrev weightedEncoding
    {d : ℕ} (P : Presentation d)
    {A : Type} (labelEncoding : BitEncoding A) :=
  listBitEncoding (prodBitEncoding labelEncoding P.bitEncoding)

noncomputable abbrev witnessStateEncoding
    {d : ℕ} (P : Presentation d)
    {A : Type} (labelEncoding : BitEncoding A) :=
  prodBitEncoding (listBitEncoding P.bitEncoding)
    (weightedEncoding P labelEncoding)

noncomputable abbrev witnessStoredEncoding
    {d : ℕ} (P : Presentation d)
    {A : Type} (labelEncoding : BitEncoding A) :=
  prodBitEncoding natBitEncoding
    (witnessStateEncoding P labelEncoding)

/-- A single physical pivot cancellation with exact sample-weight
bookkeeping. Indices outside either vector use field zero, so the
program is total on arbitrary framed input. -/
noncomputable def fieldWitnessPivotStepProgram
    {d : ℕ} (P : Presentation d)
    {A : Type} (labelEncoding : BitEncoding A) :
    Program
      ((List P.K × List (A × P.K)) ×
        (ℕ × (List P.K × List (A × P.K))))
      (List P.K × List (A × P.K))
      (prodBitEncoding
        (witnessStateEncoding P labelEncoding)
        (witnessStoredEncoding P labelEncoding))
      (witnessStateEncoding P labelEncoding) := by
  let E := P.bitEncoding
  let L := listBitEncoding E
  let W := weightedEncoding P labelEncoding
  let State := witnessStateEncoding P labelEncoding
  let Stored := witnessStoredEncoding P labelEncoding
  let Input := prodBitEncoding State Stored
  let state := projectFirst State Stored
  let stored := projectSecond State Stored
  let current := (projectFirst L W).comp state
  let accumulated := (projectSecond L W).comp state
  let pivot := (projectFirst natBitEncoding State).comp stored
  let storedData := (projectSecond natBitEncoding State).comp stored
  let source := (projectFirst L W).comp storedData
  let sourceWeights := (projectSecond L W).comp storedData
  let currentPivot := (selectFramedListGetD E 0).comp
    (pivot.fanout current)
  let sourcePivot := (selectFramedListGetD E 0).comp
    (pivot.fanout source)
  let coefficient := P.divisionProgram.comp
    (currentPivot.fanout sourcePivot)
  let nextCurrent := P.fieldPivotCancelProgram.comp
    (pivot.fanout (current.fanout source))
  let scaled := (fieldWeightedRowScaleProgram P labelEncoding).comp
    (coefficient.fanout sourceWeights)
  let nextWeights := (appendFramedList
    (prodBitEncoding labelEncoding E)).comp
      (accumulated.fanout scaled)
  exact nextCurrent.fanout nextWeights

/-- The witness pivot step program computes one pivot step. -/
@[simp] theorem fieldWitnessPivotStepProgram_run
    {d : ℕ} (P : Presentation d)
    {A : Type} (labelEncoding : BitEncoding A)
    (current : List P.K) (accumulated : List (A × P.K))
    (pivot : ℕ) (source : List P.K)
    (sourceWeights : List (A × P.K)) :
    (fieldWitnessPivotStepProgram P labelEncoding).run
      ((current, accumulated),
        (pivot, (source, sourceWeights))) =
      (P.fieldPivotCancelProgram.run
        (pivot, (current, source)),
       accumulated ++ sourceWeights.map
         (fun pair => (pair.1,
           (current[pivot]?.getD 0 /
             source[pivot]?.getD 0) * pair.2))) := by
  simp [fieldWitnessPivotStepProgram]

end SymPlGH.Bridge
