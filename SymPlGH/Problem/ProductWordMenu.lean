module

public import SymPlGH.Problem.TwoSorted.TwoSortedGradedProductOneTable

/-!
# Fixed padded words for the two graded product palettes

Each product-table label has a witness of its own grade. Pad the
witnesses with the grade-zero unit so both shores share one fixed
positive word length. An empty product is represented by units.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators

/-- One mark stays at the old vertex. The rest have fixed-length,
grade-certified lists of individual marks. -/
structure ProductWordMenu {A C K : Type} [CommMonoid K]
    (table : A → C → K) (grade : A → ℕ)
    {Label : Type} (product : Label → C → K) (productGrade : Label → ℕ)
    (order width : ℕ) where
  head : Label → A
  tail : Label → Fin width → A
  sumGrade (label : Label) :
    (grade (head label) + ∑ i, grade (tail label i)) % order = productGrade label
  prodValue (label : Label) (x : C) :
    table (head label) x * ∏ i, table (tail label i) x = product label x

end SymPlGH.TwoSorted
