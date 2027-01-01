module

public import SymPlGH.Core.ExactPivotEchelon

/-!
# Exact pivot reduction with sample-coordinate witnesses

Each pivot row carries a finite weighted list of genuine sample
labels. The field-level reduction transports those coefficients while
cancelling pivots. Its reconstruction law is unconditional; a zero
remainder yields an exact weighted sample expression. Lists are used
so this kernel is executable over supplied computable field operations.
An encoded bit-costed TM2 implementation remains separate.
-/

@[expose] public section

namespace SymPlGH

variable {F I A : Type} [Field F]

/-- A finite weighted combination of genuine sample features.
Repeated labels are permitted; the list order is computational. -/
def sampleWeightedList (feature : A → I → F) :
    List (A × F) → (I → F)
  | [] => 0
  | (sample, weight) :: rest =>
      weight • feature sample + sampleWeightedList feature rest

/-- The weighted sum of a concatenation is the sum of the weighted sums. -/
theorem sampleWeightedList_append
    (feature : A → I → F)
    (first second : List (A × F)) :
    sampleWeightedList feature (first ++ second) =
      sampleWeightedList feature first +
        sampleWeightedList feature second := by
  induction first with
  | nil => simp [sampleWeightedList]
  | cons pair first ih =>
      rcases pair with ⟨sample, weight⟩
      simp only [List.cons_append, sampleWeightedList, ih]
      abel

/-- Scaling the weights scales the weighted sum. -/
theorem sampleWeightedList_scale
    (feature : A → I → F)
    (coefficient : F) (weights : List (A × F)) :
    sampleWeightedList feature
        (weights.map fun pair => (pair.1, coefficient * pair.2)) =
      coefficient • sampleWeightedList feature weights := by
  induction weights with
  | nil => simp [sampleWeightedList]
  | cons pair weights ih =>
      rcases pair with ⟨sample, weight⟩
      simp only [List.map_cons, sampleWeightedList, ih]
      rw [smul_add, mul_smul]

/-- A derived pivot row together with exact coefficients in genuine
sample feature vectors. -/
structure WitnessedPivotRow (feature : A → I → F) where
  pivot : I
  vector : I → F
  coefficients : List (A × F)
  correct : sampleWeightedList feature coefficients = vector

/-- Forget the coordinate witness to use the echelon tests. -/
def WitnessedPivotRow.toPivotRow
    {feature : A → I → F}
    (row : WitnessedPivotRow feature) : PivotRow I F :=
  (row.pivot, row.vector)

/-- Reduce through witnessed pivot rows, accumulating an explicit
weighted list of original sample labels. -/
def witnessedPivotReduce
    {feature : A → I → F} :
    List (WitnessedPivotRow feature) →
      (I → F) → (I → F) × List (A × F)
  | [], vector => (vector, [])
  | row :: rows, vector =>
      let coefficient := vector row.pivot / row.vector row.pivot
      let rest := witnessedPivotReduce rows
        (vector - coefficient • row.vector)
      (rest.1,
        (row.coefficients.map fun pair =>
          (pair.1, coefficient * pair.2)) ++ rest.2)

/-- Witnessed reduction computes the same remainder as ordinary
pivot-row reduction after forgetting witnesses. -/
theorem witnessedPivotReduce_remainder_eq_pivotReduce
    {feature : A → I → F}
    (rows : List (WitnessedPivotRow feature))
    (vector : I → F) :
    (witnessedPivotReduce rows vector).1 =
      (pivotReduce (rows.map WitnessedPivotRow.toPivotRow)
        vector).1 := by
  induction rows generalizing vector with
  | nil => rfl
  | cons row rows ih =>
      change (witnessedPivotReduce rows
          (vector - (vector row.pivot / row.vector row.pivot) •
            row.vector)).1 =
        (pivotReduce (rows.map WitnessedPivotRow.toPivotRow)
          (vector - (vector row.pivot / row.vector row.pivot) •
            row.vector)).1
      exact ih _

/-- The input is exactly its remainder plus the recorded weighted
combination of genuine sample features. No echelon hypothesis is
needed for this reconstruction identity. -/
theorem witnessedPivotReduce_reconstruct
    {feature : A → I → F}
    (rows : List (WitnessedPivotRow feature))
    (vector : I → F) :
    vector = (witnessedPivotReduce rows vector).1 +
      sampleWeightedList feature
        (witnessedPivotReduce rows vector).2 := by
  induction rows generalizing vector with
  | nil => simp [witnessedPivotReduce, sampleWeightedList]
  | cons row rows ih =>
      let coefficient := vector row.pivot / row.vector row.pivot
      let reduced := vector - coefficient • row.vector
      have hsub : vector = reduced + coefficient • row.vector := by
        simp [reduced]
      have htail := ih reduced
      simp only [witnessedPivotReduce]
      rw [sampleWeightedList_append, sampleWeightedList_scale,
        row.correct]
      rw [htail] at hsub
      convert hsub using 1 <;> abel

end SymPlGH
