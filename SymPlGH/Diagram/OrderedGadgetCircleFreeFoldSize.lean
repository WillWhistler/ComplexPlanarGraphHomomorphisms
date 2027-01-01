module

public import SymPlGH.Diagram.OrderedGadgetCircleFreeBoundary
public import SymPlGH.Diagram.OrderedGadgetMiddleFold
public import SymPlGH.Diagram.OrderedGadgetCastPortCountShape
public import SymPlGH.Diagram.OrderedGadgetVertical
/-!
# Exact size of folds with vertex-ended boundaries

Joining two boundary strands that each end at a vertex removes their
two boundary flags and creates no free circle. Hence each step of a
middle fold removes exactly four structural entries.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

variable {R : Type} {d : ℕ}

/-- A middle step keeps the boundary vertex ended. -/
theorem middleStep_boundaryVertexEnded
    (left right remaining : ℕ)
    (gadget : OrderedGadget R d
      (left + (remaining + 1) + (remaining + 1) + right))
    (hended : gadget.shape.BoundaryVertexEnded) :
    (middleStep left right remaining gadget).shape.BoundaryVertexEnded := by
  unfold middleStep
  apply castPortCount_boundaryVertexEnded
  exact gadget.closePair_boundaryVertexEnded hended
    (middleLeftIndex left right remaining)
    (middleRightIndex left right remaining)
    (middleLeftIndex_ne_rightIndex left right remaining)

/-- A middle step on a vertex-ended gadget creates no circles. -/
theorem middleStep_circles_of_boundaryVertexEnded
    (left right remaining : ℕ)
    (gadget : OrderedGadget R d
      (left + (remaining + 1) + (remaining + 1) + right))
    (hended : gadget.shape.BoundaryVertexEnded) :
    (middleStep left right remaining gadget).shape.circles =
      gadget.shape.circles := by
  unfold middleStep
  rw [castPortCount_shape]
  exact gadget.closePair_circles_of_boundaryVertexEnded hended
    (middleLeftIndex left right remaining)
    (middleRightIndex left right remaining)
    (middleLeftIndex_ne_rightIndex left right remaining)

/-- If every boundary point of the gadget ends at a vertex, the middle fold has the same number of
    circles as the gadget. -/
theorem middleFold_circles_of_boundaryVertexEnded
    (left right remaining : ℕ)
    (gadget : OrderedGadget R d
      (left + remaining + remaining + right))
    (hended : gadget.shape.BoundaryVertexEnded) :
    (middleFold left right remaining gadget).shape.circles =
      gadget.shape.circles := by
  induction remaining with
  | zero => rfl
  | succ remaining induction =>
      exact (induction (middleStep left right remaining gadget)
        (middleStep_boundaryVertexEnded left right remaining gadget hended)).trans
          (middleStep_circles_of_boundaryVertexEnded
            left right remaining gadget hended)

end SymPlGH.Diagram.OrderedGadget
