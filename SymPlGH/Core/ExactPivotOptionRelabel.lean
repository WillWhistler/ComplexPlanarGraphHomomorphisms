module

public import SymPlGH.Core.ExactPivotCompactInsert
public import SymPlGH.Core.Finite.FiniteGeneratorFeatureRound
public import SymPlGH.Core.BoundedMonomialMatrixAction
public import SymPlGH.Core.ExactPivotSearch
/-!
# Add one distinguished target label to a compact sample basis

The existing sample labels are embedded as `some`; `none` is reserved
for a target vector. This changes only witness labels. It preserves
every numeric pivot row, its echelon law, the genuine sample span,
support, distinctness, and stored-row length bound. The operation is
useful when a fixed target must be inserted into the same selected
square as the accepted samples for a Schur bound.
-/

@[expose] public section

namespace SymPlGH

variable {F I A : Type} [Field F] [DecidableEq A]

/-- The feature map on `Option A`, with the target vector at `none`. -/
def optionTargetFeature
    (feature : A → I → F) (target : I → F) :
    Option A → I → F
  | none => target
  | some a => feature a

/-- Relabelling samples by `some` keeps the weighted sum. -/
theorem sampleWeightedList_optionSome
    (feature : A → I → F) (target : I → F)
    (weights : List (A × F)) :
    sampleWeightedList (optionTargetFeature feature target)
        (weights.map fun pair => (some pair.1, pair.2)) =
      sampleWeightedList feature weights := by
  induction weights with
  | nil => rfl
  | cons pair weights ih =>
      rcases pair with ⟨sample, weight⟩
      simp only [List.map_cons, sampleWeightedList,
        optionTargetFeature, ih]

/-- A witnessed row, relabelled to the option feature map. -/
def WitnessedPivotRow.optionSome
    (feature : A → I → F) (target : I → F)
    (row : WitnessedPivotRow feature) :
    WitnessedPivotRow (optionTargetFeature feature target) where
  pivot := row.pivot
  vector := row.vector
  coefficients := row.coefficients.map fun pair =>
    (some pair.1, pair.2)
  correct := by
    rw [sampleWeightedList_optionSome]
    exact row.correct

/-- Relabelling a witnessed row keeps its pivot row. -/
@[simp] theorem WitnessedPivotRow.optionSome_toPivotRow
    (feature : A → I → F) (target : I → F)
    (row : WitnessedPivotRow feature) :
    (row.optionSome feature target).toPivotRow =
      row.toPivotRow := rfl

/-- Relabelling samples by `some` keeps their span. -/
theorem sampleVectorSpan_optionSome
    (feature : A → I → F) (target : I → F)
    (samples : List A) :
    sampleVectorSpan (optionTargetFeature feature target)
        (samples.map some) =
      sampleVectorSpan feature samples := by
  have himage :
      optionTargetFeature feature target ''
          {label : Option A | label ∈ samples.map some} =
        feature '' {sample : A | sample ∈ samples} := by
    ext vector
    constructor
    · rintro ⟨label, hlabel, rfl⟩
      obtain ⟨sample, hsample, rfl⟩ := List.mem_map.mp hlabel
      exact ⟨sample, hsample, rfl⟩
    · rintro ⟨sample, hsample, rfl⟩
      exact ⟨some sample, List.mem_map.mpr
        ⟨sample, hsample, rfl⟩, rfl⟩
  simp only [sampleVectorSpan, himage]

/-- A compact sample basis, relabelled to the option feature map. -/
def CompactPivotSampleBasis.optionSome
    (feature : A → I → F) (target : I → F)
    (state : CompactPivotSampleBasis feature) :
    CompactPivotSampleBasis
      (optionTargetFeature feature target) where
  basis := {
    rows := state.basis.rows.map
      (WitnessedPivotRow.optionSome feature target)
    samples := state.basis.samples.map some
    echelon := by
      simpa only [List.map_map,
        WitnessedPivotRow.optionSome_toPivotRow,
        Function.comp_def] using state.basis.echelon
    sameSpan := by
      simpa only [List.map_map,
        WitnessedPivotRow.optionSome_toPivotRow,
        Function.comp_def,
        sampleVectorSpan_optionSome] using
          state.basis.sameSpan
    sameLength := by simpa using state.basis.sameLength
  }
  supported := by
    intro row hrow pair hpair
    obtain ⟨oldRow, holdRow, rfl⟩ := List.mem_map.mp hrow
    obtain ⟨oldPair, holdPair, rfl⟩ := List.mem_map.mp hpair
    exact List.mem_map.mpr ⟨oldPair.1,
      state.supported oldRow holdRow oldPair holdPair, rfl⟩
  nodupSamples := state.nodupSamples.map (Option.some_injective A)
  boundedRows := by
    intro row hrow
    obtain ⟨oldRow, holdRow, rfl⟩ := List.mem_map.mp hrow
    simpa only [WitnessedPivotRow.optionSome,
      List.length_map] using state.boundedRows oldRow holdRow

/-- Relabelling the basis by `some` keeps its pivot rows. -/
@[simp] theorem CompactPivotSampleBasis.optionSome_rows_toPivotRow
    (feature : A → I → F) (target : I → F)
    (state : CompactPivotSampleBasis feature) :
    (state.optionSome feature target).basis.rows.map
        WitnessedPivotRow.toPivotRow =
      state.basis.rows.map WitnessedPivotRow.toPivotRow := by
  simp [CompactPivotSampleBasis.optionSome,
    List.map_map, Function.comp_def]

end SymPlGH
