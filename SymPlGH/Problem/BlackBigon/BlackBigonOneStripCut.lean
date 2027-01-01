module

public import SymPlGH.Problem.BlackBigon.BlackBigonProjectedFactorCut
public import SymPlGH.Problem.Projected.ProjectedHostFactorTapes

/-!
# Separate the two seams of a strip enclosing a black-bigon corner

The original whole strip has one marked control in its child product.
Opening it retains both complete adjacent products, the named corner,
and all exterior factors in their original order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

/-- Cut the outer and inner product spines at the original unary
node and its marked child. -/
structure BlackBigonOneStripCut (host : ProjectedHostTree) (mark : LiveHostProjectorMark) where
  before : List ProjectedHostTree
  after : List ProjectedHostTree
  address : ℕ
  stripHints : List Unit
  child : ProjectedHostTree
  left : List ProjectedHostTree
  right : List ProjectedHostTree
  cornerHints : List Unit
  outer : projectedHostFactors host = before ++ .unary address stripHints child :: after
  inner : projectedHostFactors child = left ++ bareProjectedHostFlag mark cornerHints :: right

namespace BlackBigonOneStripCut

variable {host : ProjectedHostTree} {mark : LiveHostProjectorMark}
  (cut : BlackBigonOneStripCut host mark)

private theorem unaryMarks (address : ℕ) (hints : List Unit) (tree : ProjectedHostTree) :
    projectedHostMarks (.unary address hints tree) = projectedHostMarks tree := by
  simp only [projectedHostMarks,projectedHostCornerOccurrences,List.map_map]
  rfl

private theorem flag_marks (mark : LiveHostProjectorMark) (hints : List Unit) :
    projectedHostMarks (bareProjectedHostFlag mark hints) = [mark] := rfl

/-- The marks of the host are the marks of the parts before, left of and after the cut strip. -/
theorem original_marks : projectedHostMarks host =
    (cut.before.flatMap projectedHostMarks ++ cut.left.flatMap projectedHostMarks) ++
    mark :: (cut.right.flatMap projectedHostMarks ++ cut.after.flatMap projectedHostMarks) := by
  rw [← projectedHostFactors_marks host,cut.outer,List.flatMap_append,List.flatMap_cons,unaryMarks,
    ← projectedHostFactors_marks cut.child,cut.inner]
  simp only [List.flatMap_append,List.flatMap_cons,flag_marks,List.append_assoc,List.cons_append,List.nil_append]

end BlackBigonOneStripCut

namespace ProjectedHostCornerContext

/-- The enclosing unary visits of the reopened corner, in
the order from the host output to that corner. -/
def enclosingStripAddresses : ProjectedHostCornerContext → List ℕ
  | .hole _ => []
  | .strip address _ child => address :: child.enclosingStripAddresses
  | .leftFactor _ child _ | .rightFactor _ _ child => child.enclosingStripAddresses

end ProjectedHostCornerContext

end SymPlGH.Record
