module

public import SymPlGH.Diagram.OrderedGadget
public import SymPlGH.Diagram.CodeReverseVertexPorts
public import SymPlGH.Diagram.CodeClosedEdgeCutWellFormed
public import SymPlGH.Source.ShapeClosedEdgeCutPlanarity

/-!
# A literal planar two-port cut of a closed ordered gadget

Cutting a specified physical edge adds two boundary flags in the
order of the selected flag and its former mate. The cut preserves
each vertex and its ordered local ports.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode

end SymPlGH.Diagram.ShapeCode

namespace SymPlGH.Diagram.OrderedGadget

variable {K : Type} {d : ℕ}

/-- Open one selected edge of a closed physical gadget. The selected
flag becomes boundary port zero; its old mate becomes port one. -/
noncomputable def cutClosedEdge
    (gadget : OrderedGadget K d 0)
    (selected : Fin gadget.shape.flag_count) :
    OrderedGadget K d 2 where
  shape := gadget.shape.cutEdge selected
  boundaryCount_eq := by
    simp [gadget.boundaryCount_eq]
  wellFormed := gadget.shape.cutEdge_wellFormed gadget.wellFormed selected
  signature := fun vertex => gadget.signature vertex

/-- Cutting a closed edge of a gadget cuts its shape. -/
@[simp] theorem cutClosedEdge_shape
    (gadget : OrderedGadget K d 0)
    (selected : Fin gadget.shape.flag_count) :
    (gadget.cutClosedEdge selected).shape = gadget.shape.cutEdge selected := rfl

/-- Cutting a closed edge keeps the signatures. -/
@[simp] theorem cutClosedEdge_signature
    (gadget : OrderedGadget K d 0)
    (selected : Fin gadget.shape.flag_count)
    (vertex : Fin gadget.shape.vertexCount) :
    (gadget.cutClosedEdge selected).signature vertex =
      gadget.signature vertex := rfl

/-- The same physical vertices yield a planar open gadget after the
cut, including disconnected components and free circles. -/
theorem cutClosedEdge_isComponentwiseOuterPlane
    (gadget : OrderedGadget K d 0)
    (selected : Fin gadget.shape.flag_count)
    (hplane : gadget.IsComponentwiseOuterPlane) :
    (gadget.cutClosedEdge selected).IsComponentwiseOuterPlane := by
  exact SymPlGH.Source.ShapeCode.cutEdge_isPlanar
    gadget.shape gadget.wellFormed gadget.boundaryCount_eq selected hplane

end SymPlGH.Diagram.OrderedGadget
