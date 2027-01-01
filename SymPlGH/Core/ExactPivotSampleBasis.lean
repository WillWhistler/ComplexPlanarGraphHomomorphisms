module

public import SymPlGH.Core.ExactPivotSpanUpdate

/-!
# Tracking genuine samples beside derived echelon rows

The echelon rows used for exact elimination are linear combinations
of genuine sample vectors. This structure retains their source
labels and proves that both families span the same subspace after
each nonzero pivot insertion. A finite generator search can use
positive words as the labels.
-/

@[expose] public section

namespace SymPlGH

variable {F I A : Type} [Field F]

/-- Span of the feature vectors of a finite sample list. -/
def sampleVectorSpan (feature : A → I → F) (samples : List A) :
    Submodule F (I → F) :=
  Submodule.span F (feature '' {sample | sample ∈ samples})

/-- Appending a sample adds its feature vector to the span. -/
theorem sampleVectorSpan_append_singleton
    (feature : A → I → F) (samples : List A) (sample : A) :
    sampleVectorSpan feature (samples ++ [sample]) =
      Submodule.span F
        (Set.insert (feature sample)
          (feature '' {a | a ∈ samples})) := by
  have hset : {a : A | a ∈ samples ++ [sample]} =
      Set.insert sample {a : A | a ∈ samples} := by
    ext a
    simp only [Set.mem_ofPred_eq, List.mem_append,
      List.mem_singleton]
    exact or_comm
  have himage :
      feature '' Set.insert sample {a : A | a ∈ samples} =
        Set.insert (feature sample)
          (feature '' {a : A | a ∈ samples}) :=
    Set.image_insert_eq
  change Submodule.span F
      (feature '' {a : A | a ∈ samples ++ [sample]}) = _
  rw [hset, himage]

/-- Retained sample labels and echelon rows with the same span. -/
structure PivotSampleBasis (feature : A → I → F) where
  rows : List (PivotRow I F)
  samples : List A
  echelon : PivotEchelon rows
  sameSpan : pivotRowSpan rows = sampleVectorSpan feature samples
  sameLength : rows.length = samples.length

/-- The empty sample basis. -/
def PivotSampleBasis.empty (feature : A → I → F) :
    PivotSampleBasis feature where
  rows := []
  samples := []
  echelon := trivial
  sameSpan := by simp [pivotRowSpan, sampleVectorSpan]
  sameLength := rfl

/-- Retain an actual sample at a supplied nonzero pivot of its
remainder. The new echelon row is derived, while the sample list
stores the original label. -/
def PivotSampleBasis.extendAt
    (feature : A → I → F)
    (basis : PivotSampleBasis feature)
    (sample : A) (pivot : I)
    (hpivot : (pivotReduce basis.rows (feature sample)).1 pivot ≠ 0) :
    PivotSampleBasis feature where
  rows := basis.rows ++
    [(pivot, (pivotReduce basis.rows (feature sample)).1)]
  samples := basis.samples ++ [sample]
  echelon := PivotEchelon.append_remainder
    basis.rows basis.echelon (feature sample) pivot hpivot
  sameSpan := by
    rw [pivotRowSpan_append_remainder_eq_span_insert,
      sampleVectorSpan_append_singleton]
    calc
      Submodule.span F
          (Set.insert (feature sample)
            ((fun row : PivotRow I F => row.2) ''
              {row : PivotRow I F | row ∈ basis.rows})) =
          (F ∙ feature sample) ⊔ pivotRowSpan basis.rows :=
        Submodule.span_insert _ _
      _ = (F ∙ feature sample) ⊔
          sampleVectorSpan feature basis.samples := by
        rw [basis.sameSpan]
      _ = Submodule.span F
          (Set.insert (feature sample)
            (feature '' {a : A | a ∈ basis.samples})) :=
        (Submodule.span_insert _ _).symm
  sameLength := by simp [basis.sameLength]

/-- Extending appends the sample. -/
@[simp] theorem PivotSampleBasis.extendAt_samples
    (feature : A → I → F)
    (basis : PivotSampleBasis feature)
    (sample : A) (pivot : I)
    (hpivot : (pivotReduce basis.rows (feature sample)).1 pivot ≠ 0) :
    (basis.extendAt feature sample pivot hpivot).samples =
      basis.samples ++ [sample] := rfl

section ComputablePivot

variable [DecidableEq F]

/-- Try to add one independent genuine sample. `none` means its
feature vector is already in the current span, provided the supplied
coordinate order is complete. -/
def PivotSampleBasis.extend?
    (feature : A → I → F)
    (coordinateOrder : List I)
    (basis : PivotSampleBasis feature)
    (sample : A) : Option (PivotSampleBasis feature) :=
  let remainder := (pivotReduce basis.rows (feature sample)).1
  match firstNonzeroCertified? remainder coordinateOrder with
  | none => none
  | some pivot =>
      some (basis.extendAt feature sample pivot.1 pivot.2)

end ComputablePivot

end SymPlGH
