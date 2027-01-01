module

public import SymPlGH.Core.ExactPivotNormalizedAppend

/-!
# A witnessed basis with bounded stored coordinate rows

Every stored derived row has one weight per retained genuine sample
at most. A successful insertion normalizes its new remainder witness
before storing it, while preserving echelon form and the sample span.
This prevents exponential growth of stored witness rows at the
field-operation level; machine and bit-height costs are separate.
-/

@[expose] public section

namespace SymPlGH

variable {F I A : Type} [Field F] [DecidableEq A]

/-- A witnessed sample basis whose stored coordinate rows use only
retained labels and have length at most the sample count. -/
structure CompactPivotSampleBasis (feature : A → I → F) where
  basis : WitnessedPivotSampleBasis feature
  supported : basis.Supported feature
  nodupSamples : basis.samples.Nodup
  boundedRows : ∀ row ∈ basis.rows,
    row.coefficients.length ≤ basis.samples.length

/-- The empty compact sample basis. -/
def CompactPivotSampleBasis.empty
    (feature : A → I → F) :
    CompactPivotSampleBasis feature where
  basis := WitnessedPivotSampleBasis.empty feature
  supported := WitnessedPivotSampleBasis.empty_supported feature
  nodupSamples := List.nodup_nil
  boundedRows := by
    intro row hrow
    simp [WitnessedPivotSampleBasis.empty] at hrow

/-- Append a nonzero candidate remainder with a normalized witness
of exactly the new sample-list length. -/
def CompactPivotSampleBasis.extendAt
    (feature : A → I → F)
    (state : CompactPivotSampleBasis feature)
    (sample : A) (pivot : I)
    (hpivot :
      (witnessedPivotReduce state.basis.rows
        (feature sample)).1 pivot ≠ 0) :
    CompactPivotSampleBasis feature where
  basis := {
    rows := state.basis.rows ++
      [normalizedRemainderRow feature state.basis
        state.supported state.nodupSamples
        sample pivot hpivot]
    samples := state.basis.samples ++ [sample]
    echelon := by
      have hpivot' :
          (pivotReduce (state.basis.rows.map
              WitnessedPivotRow.toPivotRow)
            (feature sample)).1 pivot ≠ 0 := by
        rwa [← witnessedPivotReduce_remainder_eq_pivotReduce]
      simpa only [List.map_append, List.map_singleton,
        normalizedRemainderRow_toPivotRow] using
        (PivotEchelon.append_remainder
          (state.basis.rows.map
            WitnessedPivotRow.toPivotRow)
          state.basis.echelon (feature sample) pivot hpivot')
    sameSpan := by
      have hpivot' :
          (pivotReduce (state.basis.rows.map
              WitnessedPivotRow.toPivotRow)
            (feature sample)).1 pivot ≠ 0 := by
        rwa [← witnessedPivotReduce_remainder_eq_pivotReduce]
      have h :=
        ((state.basis.erase feature).extendAt feature
          sample pivot hpivot').sameSpan
      change pivotRowSpan
          ((state.basis.rows.map WitnessedPivotRow.toPivotRow) ++
            [(pivot,
              (pivotReduce (state.basis.rows.map
                WitnessedPivotRow.toPivotRow)
                (feature sample)).1)]) =
          sampleVectorSpan feature
            (state.basis.samples ++ [sample]) at h
      simpa only [List.map_append, List.map_singleton,
        normalizedRemainderRow_toPivotRow] using h
    sameLength := by simp [state.basis.sameLength]
  }
  supported := by
    intro row hrow pair hpair
    change row ∈ state.basis.rows ++
      [normalizedRemainderRow feature state.basis
        state.supported state.nodupSamples
        sample pivot hpivot] at hrow
    rcases List.mem_append.mp hrow with hold | hnew
    · exact List.mem_append_left _
        (state.supported row hold pair hpair)
    · have hroweq : row =
          normalizedRemainderRow feature state.basis
            state.supported state.nodupSamples
            sample pivot hpivot := by
        simpa using hnew
      subst row
      exact normalizedRemainderRow_coefficients_supported
        feature state.basis state.supported
        state.nodupSamples sample pivot hpivot pair hpair
  nodupSamples :=
    state.basis.extendAt_nodup feature state.nodupSamples
      sample pivot hpivot
  boundedRows := by
    intro row hrow
    change row ∈ state.basis.rows ++
      [normalizedRemainderRow feature state.basis
        state.supported state.nodupSamples
        sample pivot hpivot] at hrow
    rcases List.mem_append.mp hrow with hold | hnew
    · exact (state.boundedRows row hold).trans
        (by simp)
    · have hroweq : row =
          normalizedRemainderRow feature state.basis
            state.supported state.nodupSamples
            sample pivot hpivot := by
        simpa using hnew
      subst row
      simp

end SymPlGH
