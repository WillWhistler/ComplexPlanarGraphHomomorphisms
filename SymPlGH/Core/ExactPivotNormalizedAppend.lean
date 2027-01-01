module

public import SymPlGH.Core.ExactPivotWitnessNormalize

/-!
# Bounded witness length for a new pivot row

After reducing a candidate, normalize its remainder's sample
coefficients against the distinct retained labels plus that candidate.
The new row has exactly one coefficient per label and the same
feature vector and ordinary pivot as the unnormalized update.
This local normalization is a kernel of a polynomial-size witnessed
basis builder.
-/

@[expose] public section

namespace SymPlGH

variable {F I A : Type} [Field F] [DecidableEq A]

/-- Append a candidate remainder whose sample-coordinate witness
is normalized to one entry per old sample plus the candidate. -/
def normalizedRemainderRow
    (feature : A → I → F)
    (basis : WitnessedPivotSampleBasis feature)
    (hsupport : basis.Supported feature)
    (hnodup : basis.samples.Nodup)
    (sample : A) (pivot : I)
    (hpivot :
      (witnessedPivotReduce basis.rows (feature sample)).1 pivot ≠ 0) :
    WitnessedPivotRow feature where
  pivot := pivot
  vector := (witnessedPivotReduce basis.rows (feature sample)).1
  coefficients := normalizeSampleWeights
    (basis.samples ++ [sample])
    (witnessedRemainderCoefficients feature basis.rows sample)
  correct := by
    have hnew :
        witnessedRemainderRow feature basis.rows sample pivot ∈
          (basis.extendAt feature sample pivot hpivot).rows := by
      change witnessedRemainderRow feature basis.rows sample pivot ∈
        basis.rows ++ [witnessedRemainderRow feature
          basis.rows sample pivot]
      simp
    have hraw :
        ∀ pair ∈ witnessedRemainderCoefficients feature
            basis.rows sample,
          pair.1 ∈ basis.samples ++ [sample] := by
      exact (basis.extendAt_supported feature hsupport
        sample pivot hpivot)
        (witnessedRemainderRow feature basis.rows sample pivot)
        hnew
    calc
      sampleWeightedList feature
          (normalizeSampleWeights (basis.samples ++ [sample])
            (witnessedRemainderCoefficients feature
              basis.rows sample)) =
        sampleWeightedList feature
          (witnessedRemainderCoefficients feature
            basis.rows sample) :=
        normalizeSampleWeights_correct feature
          (basis.samples ++ [sample])
          (basis.extendAt_nodup feature hnodup
            sample pivot hpivot)
          _ hraw
      _ = (witnessedPivotReduce basis.rows
          (feature sample)).1 :=
        witnessedRemainderCoefficients_correct
          feature basis.rows sample

/-- The normalised remainder row has one more coefficient than the basis has samples. -/
@[simp] theorem normalizedRemainderRow_coefficients_length
    (feature : A → I → F)
    (basis : WitnessedPivotSampleBasis feature)
    (hsupport : basis.Supported feature)
    (hnodup : basis.samples.Nodup)
    (sample : A) (pivot : I)
    (hpivot :
      (witnessedPivotReduce basis.rows (feature sample)).1 pivot ≠ 0) :
    (normalizedRemainderRow feature basis hsupport hnodup
      sample pivot hpivot).coefficients.length =
        basis.samples.length + 1 := by
  simpa [normalizedRemainderRow] using
    normalizeSampleWeights_length (F := F)
      (basis.samples ++ [sample])
      (witnessedRemainderCoefficients feature basis.rows sample)

/-- The coefficients of the normalized remainder row are supported on the samples. -/
theorem normalizedRemainderRow_coefficients_supported
    (feature : A → I → F)
    (basis : WitnessedPivotSampleBasis feature)
    (hsupport : basis.Supported feature)
    (hnodup : basis.samples.Nodup)
    (sample : A) (pivot : I)
    (hpivot :
      (witnessedPivotReduce basis.rows (feature sample)).1 pivot ≠ 0) :
    ∀ pair ∈
        (normalizedRemainderRow feature basis hsupport hnodup
          sample pivot hpivot).coefficients,
      pair.1 ∈ basis.samples ++ [sample] := by
  exact normalizeSampleWeights_supported
    (F := F) (basis.samples ++ [sample])
    (witnessedRemainderCoefficients feature basis.rows sample)

/-- The normalised remainder row of a sample at a pivot, as a pivot row, is that pivot together
    with the remainder of the sample's feature after reduction by the basis rows. -/
theorem normalizedRemainderRow_toPivotRow
    (feature : A → I → F)
    (basis : WitnessedPivotSampleBasis feature)
    (hsupport : basis.Supported feature)
    (hnodup : basis.samples.Nodup)
    (sample : A) (pivot : I)
    (hpivot :
      (witnessedPivotReduce basis.rows (feature sample)).1 pivot ≠ 0) :
    (normalizedRemainderRow feature basis hsupport hnodup
      sample pivot hpivot).toPivotRow =
      (pivot,
        (pivotReduce (basis.rows.map WitnessedPivotRow.toPivotRow)
          (feature sample)).1) := by
  simp only [normalizedRemainderRow,
    WitnessedPivotRow.toPivotRow]
  rw [witnessedPivotReduce_remainder_eq_pivotReduce]

end SymPlGH
