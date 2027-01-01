module

public import SymPlGH.Bridge.Group.GroupActualAnnularGroupedBlockSchedule
public import SymPlGH.Bridge.Finite.FiniteLabelGroupedPositionTable
public import SymPlGH.Complexity.Structured.FiniteLabelGroupedOccurrences
public import SymPlGH.Bridge.Group.GroupActualAnnularHostWireSchedule
public import SymPlGH.Core.AdjacentTranspositionQuadraticWord
public import SymPlGH.Bridge.VariableLabelFixedComparison

/-!
# Annular wiring for bounded numeric incidence rows

A numeric incidence row and its input-dependent unary label bound
retype to a finite-label row. The uniform grouping printer agrees
exactly with the finite-label printer, and the resulting physical
wiring has the same assignment and item-count equations.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F] {d : ℕ}

/-- Read one bounded numeric label as an element of its supplied
finite label type. -/
def boundedNumericIncidenceAt
    (row : List ℕ) (bound : ℕ)
    (hbound : ∀ label ∈ row, label < bound)
    (index : Fin row.length) : Fin bound :=
  ⟨row.get index, hbound _ (List.get_mem row index)⟩

/-- The bounded incidence entry is the row entry. -/
@[simp] theorem boundedNumericIncidenceAt_val
    (row : List ℕ) (bound : ℕ)
    (hbound : ∀ label ∈ row, label < bound)
    (index : Fin row.length) :
    (boundedNumericIncidenceAt row bound hbound index).val =
      row.get index := rfl

end SymPlGH.Bridge
