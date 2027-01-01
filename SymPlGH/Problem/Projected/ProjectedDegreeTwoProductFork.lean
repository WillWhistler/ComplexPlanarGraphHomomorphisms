module

public import SymPlGH.Problem.Projected.ProjectedHostProductCut
public import SymPlGH.Problem.White.WhiteBigonProjectedFaceRead

/-!
# The centred interval on a shared product

The kept and retired controls are the first and last marked
leaves of one measured product interval. The product paths expose
whole sibling operands and the common path holds every enclosing
paid strip. The centre is the only original live flag in the
saved middle.
-/

@[expose] public section

namespace SymPlGH.Record

namespace ProjectedHostCornerContext

end ProjectedHostCornerContext

private theorem hostMarks_binary (first last : ProjectedHostTree) (hints : List Unit) :
    projectedHostMarks (.binary () hints first last) = projectedHostMarks first ++ projectedHostMarks last := by
  simp only [projectedHostMarks,projectedHostCornerOccurrences,List.map_append,List.map_map]
  rfl

/-- The marks of the factors of a projected host tree, concatenated, are the marks of the tree. -/
theorem projectedHostFactors_marks (tree : ProjectedHostTree) :
    (projectedHostFactors tree).flatMap projectedHostMarks = projectedHostMarks tree := by
  induction tree with
  | leaf hints tag => simp [projectedHostFactors]
  | unary address hints child prior => simp [projectedHostFactors]
  | binary tag hints first last left right =>
    cases tag
    rw [projectedHostFactors,List.flatMap_append,left,right,hostMarks_binary]

namespace ProjectedHostDegreeTwoCut

end ProjectedHostDegreeTwoCut

end SymPlGH.Record
