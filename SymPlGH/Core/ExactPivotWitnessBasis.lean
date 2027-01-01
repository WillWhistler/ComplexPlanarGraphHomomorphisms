module

public import SymPlGH.Core.ExactPivotWitnessAppend
public import SymPlGH.Core.ExactPivotSampleBasis

/-!
# A sample basis retaining exact coordinates of derived rows

This extends the certified echelon/sample basis with explicit
weighted-list witnesses for every derived row. A target in its span
can be reduced to a computed weighted expression in the genuine
sample labels. The field-level algorithm and its correctness are
separate from an encoded polynomial-bit-cost implementation.
-/

@[expose] public section

namespace SymPlGH

variable {F I A : Type} [Field F]

/-- Certified echelon rows, genuine sample labels, and exact
sample-coordinate witnesses attached to each derived row. -/
structure WitnessedPivotSampleBasis (feature : A → I → F) where
  rows : List (WitnessedPivotRow feature)
  samples : List A
  echelon : PivotEchelon (rows.map WitnessedPivotRow.toPivotRow)
  sameSpan : pivotRowSpan
      (rows.map WitnessedPivotRow.toPivotRow) =
    sampleVectorSpan feature samples
  sameLength : rows.length = samples.length

/-- Forget the coefficient witnesses, retaining the previously
proved exact pivot sample-basis interface. -/
def WitnessedPivotSampleBasis.erase
    (feature : A → I → F)
    (basis : WitnessedPivotSampleBasis feature) :
    PivotSampleBasis feature where
  rows := basis.rows.map WitnessedPivotRow.toPivotRow
  samples := basis.samples
  echelon := basis.echelon
  sameSpan := basis.sameSpan
  sameLength := by simpa using basis.sameLength

/-- The empty witnessed sample basis. -/
def WitnessedPivotSampleBasis.empty
    (feature : A → I → F) :
    WitnessedPivotSampleBasis feature where
  rows := []
  samples := []
  echelon := trivial
  sameSpan := by simp [pivotRowSpan, sampleVectorSpan]
  sameLength := rfl

/-- Append the candidate's nonzero remainder, carrying its exact
linear-combination witness forward. -/
def WitnessedPivotSampleBasis.extendAt
    (feature : A → I → F)
    (basis : WitnessedPivotSampleBasis feature)
    (sample : A) (pivot : I)
    (hpivot :
      (witnessedPivotReduce basis.rows (feature sample)).1 pivot ≠ 0) :
    WitnessedPivotSampleBasis feature where
  rows := basis.rows ++
    [witnessedRemainderRow feature basis.rows sample pivot]
  samples := basis.samples ++ [sample]
  echelon := witnessedRemainderRow_append_echelon
    feature basis.rows basis.echelon sample pivot hpivot
  sameSpan := by
    have hpivot' :
        (pivotReduce (basis.rows.map
            WitnessedPivotRow.toPivotRow)
          (feature sample)).1 pivot ≠ 0 := by
      rwa [← witnessedPivotReduce_remainder_eq_pivotReduce]
    have h :=
      ((basis.erase feature).extendAt feature sample pivot
        hpivot').sameSpan
    change pivotRowSpan
        ((basis.rows.map WitnessedPivotRow.toPivotRow) ++
          [(pivot,
            (pivotReduce (basis.rows.map
              WitnessedPivotRow.toPivotRow)
              (feature sample)).1)]) =
        sampleVectorSpan feature (basis.samples ++ [sample]) at h
    simpa only [List.map_append, List.map_singleton,
      witnessedRemainderRow_toPivotRow] using h
  sameLength := by simp [basis.sameLength]

end SymPlGH
