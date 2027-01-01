module

public import SymPlGH.Core.ExactPivotWitnessReduction

/-!
# Retaining coordinates when a new pivot row is appended

The ordinary pivot search appends a candidate's nonzero remainder.
Here that new derived row receives an executable weighted-list witness
in the original sample labels. This is the coordinate bookkeeping
needed by a constructive finite-generator basis search.
-/

@[expose] public section

namespace SymPlGH

variable {F I A : Type} [Field F]

/-- The exact weighted-list coefficients of a candidate remainder:
the candidate itself minus the rows cancelled during reduction. -/
def witnessedRemainderCoefficients
    (feature : A → I → F)
    (rows : List (WitnessedPivotRow feature))
    (sample : A) : List (A × F) :=
  (sample, 1) ::
    ((witnessedPivotReduce rows (feature sample)).2.map
      fun pair => (pair.1, -pair.2))

/-- Weighting the features by the witnessed remainder coefficients of a sample gives the remainder
    of the sample's feature after pivot reduction by the rows. -/
theorem witnessedRemainderCoefficients_correct
    (feature : A → I → F)
    (rows : List (WitnessedPivotRow feature))
    (sample : A) :
    sampleWeightedList feature
        (witnessedRemainderCoefficients feature rows sample) =
      (witnessedPivotReduce rows (feature sample)).1 := by
  have h := witnessedPivotReduce_reconstruct rows (feature sample)
  unfold witnessedRemainderCoefficients
  simp only [sampleWeightedList, one_smul]
  rw [show
      sampleWeightedList feature
          ((witnessedPivotReduce rows (feature sample)).2.map
            fun pair => (pair.1, -pair.2)) =
        (-1 : F) • sampleWeightedList feature
          (witnessedPivotReduce rows (feature sample)).2 by
      simpa only [neg_one_mul] using
        sampleWeightedList_scale feature (-1 : F)
          (witnessedPivotReduce rows (feature sample)).2]
  rw [neg_one_smul]
  simpa only [sub_eq_add_neg] using
    (eq_sub_iff_add_eq.mpr h.symm).symm

/-- The derived remainder row, with an exact sample-coordinate
witness. Its designated pivot need not yet be nonzero. -/
def witnessedRemainderRow
    (feature : A → I → F)
    (rows : List (WitnessedPivotRow feature))
    (sample : A) (pivot : I) :
    WitnessedPivotRow feature where
  pivot := pivot
  vector := (witnessedPivotReduce rows (feature sample)).1
  coefficients :=
    witnessedRemainderCoefficients feature rows sample
  correct :=
    witnessedRemainderCoefficients_correct feature rows sample

/-- Appending the witnessed remainder is the same ordinary echelon
update after forgetting coordinate witnesses. -/
theorem witnessedRemainderRow_toPivotRow
    (feature : A → I → F)
    (rows : List (WitnessedPivotRow feature))
    (sample : A) (pivot : I) :
    (witnessedRemainderRow feature rows sample pivot).toPivotRow =
      (pivot,
        (pivotReduce (rows.map WitnessedPivotRow.toPivotRow)
          (feature sample)).1) := by
  simp only [witnessedRemainderRow,
    WitnessedPivotRow.toPivotRow]
  rw [witnessedPivotReduce_remainder_eq_pivotReduce]

/-- A nonzero candidate remainder can be appended while preserving
the ordinary echelon invariant and its sample-coordinate witness. -/
theorem witnessedRemainderRow_append_echelon
    (feature : A → I → F)
    (rows : List (WitnessedPivotRow feature))
    (hechelon : PivotEchelon
      (rows.map WitnessedPivotRow.toPivotRow))
    (sample : A) (pivot : I)
    (hpivot :
      (witnessedPivotReduce rows (feature sample)).1 pivot ≠ 0) :
    PivotEchelon
      ((rows ++ [witnessedRemainderRow feature rows sample pivot]).map
        WitnessedPivotRow.toPivotRow) := by
  simp only [List.map_append, List.map_singleton]
  rw [witnessedRemainderRow_toPivotRow]
  apply PivotEchelon.append_remainder
    (rows.map WitnessedPivotRow.toPivotRow)
    hechelon (feature sample) pivot
  rwa [← witnessedPivotReduce_remainder_eq_pivotReduce]

end SymPlGH
