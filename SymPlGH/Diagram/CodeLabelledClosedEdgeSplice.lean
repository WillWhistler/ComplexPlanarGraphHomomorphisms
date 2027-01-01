module

public import SymPlGH.Diagram.CodeLabelledClosedEdgeCut
public import SymPlGH.Diagram.CodeClosedEdgeSplice
public import SymPlGH.Diagram.CodeLabelledDisjointUnionDependentMachine
public import SymPlGH.Diagram.CodeLabelledBoundaryReverseDependentMachine
public import SymPlGH.Diagram.CodeLabelledGlueFoldDependentMachine

/-!
# Labelled splice of a two-boundary gadget into one closed edge

The dependent-label constructor carries every host and gadget vertex
label through the same numeric cut, disjoint union, boundary reversal
and complete two-pair glue as `ShapeCode.spliceClosedEdge`.
-/

@[expose] public section

namespace SymPlGH.Diagram.LabelledCode

/-- The certified labelled fold input for one closed-edge splice. -/
noncomputable def prepareClosedEdgeSpliceDependent
    {SignatureCode : ℕ → Type}
    (host : LabelledCode SignatureCode)
    (hhost : host.shape.WellFormed)
    (hclosed : host.shape.boundaryCount = 0)
    (selected : Fin host.shape.flag_count)
    (gadget : LabelledCode SignatureCode)
    (hgadget : gadget.shape.WellFormed)
    (htwo : gadget.shape.boundaryCount = 2) :
    ValidInterfaceGlueInputDependent SignatureCode where
  shapeInput :=
    { outer := 0
      arity := 2
      input := ShapeCode.prepareClosedEdgeSplice
        host.shape hhost hclosed selected
        gadget.shape hgadget htwo }
  signatureCode :=
    (disjointUnionDependent
      (host.cutEdge selected)
      gadget.reverseBoundaryDependent).signatureCode

/-- The actual labelled output after pairing both exposed host ends
with the opposite-colour gadget boundary ends. -/
noncomputable def spliceClosedEdgeDependent
    {SignatureCode : ℕ → Type}
    (host : LabelledCode SignatureCode)
    (hhost : host.shape.WellFormed)
    (hclosed : host.shape.boundaryCount = 0)
    (selected : Fin host.shape.flag_count)
    (gadget : LabelledCode SignatureCode)
    (hgadget : gadget.shape.WellFormed)
    (htwo : gadget.shape.boundaryCount = 2) :
    LabelledCode SignatureCode :=
  glueInterfaceDependent
    (prepareClosedEdgeSpliceDependent host hhost hclosed selected
      gadget hgadget htwo)

/-- Splicing at a labelled edge splices the shape. -/
@[simp] theorem spliceClosedEdgeDependent_shape
    {SignatureCode : ℕ → Type}
    (host : LabelledCode SignatureCode)
    (hhost : host.shape.WellFormed)
    (hclosed : host.shape.boundaryCount = 0)
    (selected : Fin host.shape.flag_count)
    (gadget : LabelledCode SignatureCode)
    (hgadget : gadget.shape.WellFormed)
    (htwo : gadget.shape.boundaryCount = 2) :
    (spliceClosedEdgeDependent host hhost hclosed selected
      gadget hgadget htwo).shape =
      host.shape.spliceClosedEdge hhost hclosed selected
        gadget.shape hgadget htwo := by
  rfl

/-- The spliced code is closed. -/
@[simp] theorem spliceClosedEdgeDependent_boundaryCount
    {SignatureCode : ℕ → Type}
    (host : LabelledCode SignatureCode)
    (hhost : host.shape.WellFormed)
    (hclosed : host.shape.boundaryCount = 0)
    (selected : Fin host.shape.flag_count)
    (gadget : LabelledCode SignatureCode)
    (hgadget : gadget.shape.WellFormed)
    (htwo : gadget.shape.boundaryCount = 2) :
    (spliceClosedEdgeDependent host hhost hclosed selected
      gadget hgadget htwo).shape.boundaryCount = 0 := by
  rw [spliceClosedEdgeDependent_shape]
  exact host.shape.spliceClosedEdge_boundaryCount hhost hclosed
    selected gadget.shape hgadget htwo

end SymPlGH.Diagram.LabelledCode
