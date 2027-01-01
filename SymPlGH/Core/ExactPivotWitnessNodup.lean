module

public import SymPlGH.Core.ExactPivotWitnessSupport
public import SymPlGH.Core.ExactPivotWitnessInsert
public import SymPlGH.Core.Finite.FiniteGeneratorFeatureRound
public import SymPlGH.Core.ExactPivotSampleBasis
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import SymPlGH.Core.BoundedMatrixWordFeatureSamples
public import SymPlGH.Core.PolynomialFeatureClosureSpan
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
/-!
# Distinct genuine labels in the witnessed basis

A repeated sample label has the same feature vector and cannot
produce a nonzero echelon remainder. Hence every successful pivot
insertion appends a label absent from the current sample list, and
the deterministic L-round positive-word basis has no duplicates.
-/

@[expose] public section

namespace SymPlGH

variable {F I A : Type} [Field F]

/-- A sample with a new pivot is not already a basis sample. -/
theorem WitnessedPivotSampleBasis.extendAt_sample_not_mem
    (feature : A → I → F)
    (basis : WitnessedPivotSampleBasis feature)
    (sample : A) (pivot : I)
    (hpivot :
      (witnessedPivotReduce basis.rows (feature sample)).1 pivot ≠ 0) :
    sample ∉ basis.samples := by
  intro hsample
  have hmem : feature sample ∈
      sampleVectorSpan feature basis.samples :=
    Submodule.subset_span ⟨sample, hsample, rfl⟩
  have hrow : feature sample ∈
      pivotRowSpan
        (basis.rows.map WitnessedPivotRow.toPivotRow) := by
    rw [basis.sameSpan]
    exact hmem
  have hzero :
      (witnessedPivotReduce basis.rows
        (feature sample)).1 = 0 := by
    rw [witnessedPivotReduce_remainder_eq_pivotReduce]
    exact (pivotReduce_echelon_zero_iff_mem_span
      (basis.rows.map WitnessedPivotRow.toPivotRow)
        basis.echelon (feature sample)).mpr hrow
  exact hpivot (congrFun hzero pivot)

/-- Extending a basis keeps its samples distinct. -/
theorem WitnessedPivotSampleBasis.extendAt_nodup
    (feature : A → I → F)
    (basis : WitnessedPivotSampleBasis feature)
    (hnodup : basis.samples.Nodup)
    (sample : A) (pivot : I)
    (hpivot :
      (witnessedPivotReduce basis.rows (feature sample)).1 pivot ≠ 0) :
    (basis.extendAt feature sample pivot hpivot).samples.Nodup := by
  change (basis.samples ++ [sample]).Nodup
  simpa only [List.concat_eq_append] using
    (List.nodup_concat basis.samples sample).mpr
      ⟨basis.extendAt_sample_not_mem
        feature sample pivot hpivot, hnodup⟩

section ComputableInsert

variable [DecidableEq F]

end ComputableInsert

end SymPlGH
