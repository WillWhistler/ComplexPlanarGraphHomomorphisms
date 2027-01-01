module

public import SymPlGH.Problem.White.WhiteBigonRetainedProjectors

/-!
# An original corner inside a placed host product

The context retains each original unary strip and full sibling
subtree. Replacing the hole leaves the surrounding products in
their original order. A path records the sibling widths in the
same postorder tape, starting at the host output.
-/

@[expose] public section

namespace SymPlGH.Record

/-- A strip address, or a product side and the other subtree's
postorder width. The side bit is true for a right child. -/
abbrev ProjectedHostCornerStep := ℕ ⊕ (Bool × ℕ)

/-- The original label, its token position, and the path from
the output to that token. -/
abbrev ProjectedHostCornerOccurrence := LiveHostProjectorMark × (ℕ × List ProjectedHostCornerStep)

/-- A corner occurrence moved one step down, below a node at the given offset. -/
def ProjectedHostCornerOccurrence.below (offset : ℕ) (step : ProjectedHostCornerStep)
    (atCorner : ProjectedHostCornerOccurrence) : ProjectedHostCornerOccurrence :=
  (atCorner.1,offset + atCorner.2.1,step :: atCorner.2.2)

/-- Paths ordered by the original left-to-right product visits. -/
def projectedHostCornerOccurrences : ProjectedHostTree → List ProjectedHostCornerOccurrence
  | .leaf (some (.inr mark)) _ => [(mark,0,[])]
  | .leaf _ _ => []
  | .unary address _ child =>
      (projectedHostCornerOccurrences child).map (ProjectedHostCornerOccurrence.below 0 (.inl address))
  | .binary _ _ left right =>
      (projectedHostCornerOccurrences left).map
        (ProjectedHostCornerOccurrence.below 0 (.inr (false,right.nodeCount))) ++
      (projectedHostCornerOccurrences right).map
        (ProjectedHostCornerOccurrence.below left.nodeCount (.inr (true,left.nodeCount)))

/-- A one-hole context in a projected host tree, recording the strips and factor sides passed on
    the way to the hole. -/
inductive ProjectedHostCornerContext where
  | hole (choices : List Unit)
  | strip (address : ℕ) (choices : List Unit) (child : ProjectedHostCornerContext)
  | leftFactor (choices : List Unit) (child : ProjectedHostCornerContext) (right : ProjectedHostTree)
  | rightFactor (choices : List Unit) (left : ProjectedHostTree) (child : ProjectedHostCornerContext)

namespace ProjectedHostCornerContext

/-- Insert a tree at the selected input, keeping every original
operation and its other operand. -/
def fill : ProjectedHostCornerContext → ProjectedHostTree → ProjectedHostTree
  | .hole _, value => value
  | .strip address choices child, value => .unary address choices (child.fill value)
  | .leftFactor choices child right, value => .binary () choices (child.fill value) right
  | .rightFactor choices left child, value => .binary () choices left (child.fill value)

/-- The choices at the hole of a corner context. -/
def leafChoices : ProjectedHostCornerContext → List Unit
  | .hole choices => choices
  | .strip _ _ child | .leftFactor _ child _ | .rightFactor _ _ child => child.leafChoices

/-- The projected host tree obtained by filling the hole of a context with a leaf at the given
    mark. -/
def atMark (context : ProjectedHostCornerContext) (mark : LiveHostProjectorMark) : ProjectedHostTree :=
  context.fill (.leaf (some (.inr mark)) context.leafChoices)

/-- The code of a corner context: its hole offset and its list of steps. -/
def code : ProjectedHostCornerContext → ℕ × List ProjectedHostCornerStep
  | .hole _ => (0,[])
  | .strip address _ child => (child.code.1,.inl address :: child.code.2)
  | .leftFactor _ child right => (child.code.1,.inr (false,right.nodeCount) :: child.code.2)
  | .rightFactor _ left child => (left.nodeCount+child.code.1,.inr (true,left.nodeCount) :: child.code.2)

end ProjectedHostCornerContext
end SymPlGH.Record
