module

public import SymPlGH.Core.ExactPivotSearch

/-!
# Span preserved by a pivot-basis insertion

Appending a reduced remainder as a pivot row changes the row span
exactly as adjoining the original input vector. This is the invariant
needed to track genuine positive-word sample vectors alongside
derived echelon rows in the effective basis builder.
-/

@[expose] public section

namespace SymPlGH

variable {F I : Type} [Field F]

/-- The span of the vector parts of a list of designated pivot rows. -/
def pivotRowSpan (rows : List (PivotRow I F)) :
    Submodule F (I → F) :=
  Submodule.span F
    ((fun row : PivotRow I F => row.2) ''
      {row : PivotRow I F | row ∈ rows})

/-- Inserting a reduced row represents exactly the same subspace as
adjoining its unreduced input vector. -/
theorem pivotRowSpan_append_remainder_eq_span_insert
    (rows : List (PivotRow I F)) (vector : I → F)
    (pivot : I) :
    pivotRowSpan
        (rows ++ [(pivot, (pivotReduce rows vector).1)]) =
      Submodule.span F
        (Set.insert vector
          ((fun row : PivotRow I F => row.2) ''
            {row : PivotRow I F | row ∈ rows})) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro basis ⟨row, hrow, rfl⟩
    rcases List.mem_append.mp hrow with hold | hnew
    · exact Submodule.subset_span
        (Set.mem_insert_of_mem _ ⟨row, hold, rfl⟩)
    · have hr : row =
          (pivot, (pivotReduce rows vector).1) := by
        simpa using hnew
      subst row
      exact pivotReduce_remainder_mem_span_insert_vector
        rows vector
  · apply Submodule.span_le.mpr
    rintro basis (hnew | ⟨row, hold, rfl⟩)
    · subst basis
      exact pivotReduce_vector_mem_span_append_remainder
        rows vector pivot
    · exact Submodule.subset_span
        ⟨row, List.mem_append_left _ hold, rfl⟩

end SymPlGH
