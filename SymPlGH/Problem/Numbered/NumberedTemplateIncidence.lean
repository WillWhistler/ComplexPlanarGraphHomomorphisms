module

public import SymPlGH.Problem.Numbered.NumberedDiamondTyping
public import PlanarHom.GraphDegreeSemantics
public import PlanarHom.PlanarStretchDegree

/-!
# Read incidence at the numbered ports of an ordinary template

The same absolute vertex numbering is used by the edge list,
the degree counter and the two-terminal planar drawing.
-/

@[expose] public section

namespace PlanarHom.FixedGadgetNetwork

open Complexity
open GraphDegreeMachines

/-- The two terminals of a two-boundary template are its vertices 0 and 1. -/
@[simp] theorem Template.terminalVertices_left_val (t : Template) (boundary : t.boundary = 2) (b : Bool) :
    (t.terminalVertices boundary (.inl b)).val = if b then 1 else 0 := by
  cases b <;> rfl

/-- Private template vertices are numbered after the two terminals. -/
@[simp] theorem Template.terminalVertices_private_val (t : Template) (boundary : t.boundary = 2)
    (v : Fin t.privateCount) : (t.terminalVertices boundary (.inr v)).val = 2+v.val := rfl

/-- Each edge of the edge gadget of a two-boundary template starts at the vertex recorded as the
    edge's first endpoint. -/
theorem Template.edgeGadget_src_val (t : Template) (boundary : t.boundary = 2)
    {bt ut : ℕ} (valid : t.code.Valid bt ut) (e : Fin t.edges.length) :
    (t.terminalVertices boundary ((t.edgeGadget boundary valid).src e)).val = (t.edges.get e).1 := by
  exact congrArg Fin.val ((t.terminalVertices boundary).apply_symm_apply ((t.code.toMultiGraph valid).src e))

/-- Each edge of the edge gadget of a two-boundary template ends at the vertex recorded as the
    edge's second endpoint. -/
theorem Template.edgeGadget_dst_val (t : Template) (boundary : t.boundary = 2)
    {bt ut : ℕ} (valid : t.code.Valid bt ut) (e : Fin t.edges.length) :
    (t.terminalVertices boundary ((t.edgeGadget boundary valid).dst e)).val = (t.edges.get e).2.1 := by
  exact congrArg Fin.val ((t.terminalVertices boundary).apply_symm_apply ((t.code.toMultiGraph valid).dst e))

end PlanarHom.FixedGadgetNetwork
