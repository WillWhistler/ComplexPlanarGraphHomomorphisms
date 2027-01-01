module

public import SymPlGH.Core.ExactPivotSampleBasis

/-!
# Total one-sample insertion into an exact feature basis

The certified pivot search returns an optional new basis. This total
insertion keeps the old basis when the candidate is dependent and
otherwise adopts the extended basis. It always retains the old span
and covers the candidate when the coordinate order is complete.
-/

@[expose] public section

namespace SymPlGH

variable {F I A : Type} [Field F] [DecidableEq F]

/-- The span of the features of a sample list is monotone in the list. -/
theorem sampleVectorSpan_mono
    (feature : A → I → F) (first second : List A)
    (hsubset : ∀ a ∈ first, a ∈ second) :
    sampleVectorSpan feature first ≤
      sampleVectorSpan feature second := by
  apply Submodule.span_mono
  rintro vector ⟨a, ha, rfl⟩
  exact ⟨a, hsubset a ha, rfl⟩

/-- Total exact basis update: keep the old basis on a dependent
candidate, otherwise retain the newly found genuine sample. -/
def PivotSampleBasis.insert
    (feature : A → I → F)
    (coordinateOrder : List I)
    (basis : PivotSampleBasis feature)
    (sample : A) : PivotSampleBasis feature :=
  (basis.extend? feature coordinateOrder sample).getD basis

/-- Process a finite candidate list in its supplied order. -/
def PivotSampleBasis.insertMany
    (feature : A → I → F)
    (coordinateOrder : List I)
    (basis : PivotSampleBasis feature)
    (candidates : List A) : PivotSampleBasis feature :=
  candidates.foldl
    (fun state sample => state.insert feature coordinateOrder sample)
    basis

end SymPlGH
