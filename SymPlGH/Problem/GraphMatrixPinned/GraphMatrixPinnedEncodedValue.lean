module

public import SymPlGH.Problem.GraphMatrixPinned.GraphMatrixPinnedEncodedSource
public import SymPlGH.Problem.GraphMatrixPinned.GraphMatrixPinnedSubstitution

/-!
# Value of an encoded singleton-pinned two-equivalence source

The physical source retains each singleton pin and diagonal mark. Reading
the checked rows gives precisely the unary predicates in the pinned
weighted-CSP sum. Polynomial evaluation commutes with this value, even
when the physical rows contain repeated or conflicting constraints.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

variable {k l : ℕ}

/-- Evaluate the two equality words and the two physically stored unary
rows of a checked pinned source. -/
noncomputable def pinnedTwoEquivCodeValue
    {R : Type*} [CommSemiring R]
    (M : Fin k → Fin l → R)
    (source : PinnedTwoEquivCode k l)
    (diagonalRelation : Fin k × Fin l → Prop) : R :=
  twoEquivPinnedValue M source.val.1
    source.pins source.diagonal diagonalRelation

/-- The extended substitution identity on the checked encoded source,
including repeated or conflicting physical unary rows. -/
theorem pinnedTwoEquivCodeValue_eval
    (B : Fin k → Fin l → Polynomial ℤ)
    (source : PinnedTwoEquivCode k l)
    (diagonalRelation : Fin k × Fin l → Prop)
    (point : ℤ) :
    pinnedTwoEquivCodeValue
      (fun i j => Polynomial.eval point (B i j))
      source diagonalRelation =
    Polynomial.eval point
      (pinnedTwoEquivCodeValue B source diagonalRelation) := by
  exact twoEquivPinnedValue_eval B source.val.1
    source.pins source.diagonal diagonalRelation point

end SymPlGH.Problem.GraphMatrix
