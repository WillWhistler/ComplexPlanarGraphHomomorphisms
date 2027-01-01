module

public import SymPlGH.Diagram.OrderedGadget
public import SymPlGH.Diagram.CodeOrientedSubstitutionSignature
public import SymPlGH.Diagram.CodeGlueFoldSize
public import SymPlGH.Source.ShapeOrientedInterfaceSubadditivity

/-!
# The planar shape of oriented gadget insertion

The gadget boundary is reversed before it is joined to a selected host
vertex. This module exposes the shape-level planarity theorem
at the typed-gadget interface, and gives the output its transported vertex
signatures. The contraction evaluation law is in
`OrderedGadgetInsertionDenotation`.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

universe u

variable {R : Type u} {domainCardinality : ℕ}

/-- Insert the shape of a gadget into a host vertex, with the complete
gadget boundary order reversed at the interface. -/
noncomputable def insertedShape {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (gadget :
      OrderedGadget R domainCardinality (host.shape.arity removed)) :
    ShapeCode :=
  host.shape.substituteReversedBoundary
    host.wellFormed removed gadget.shape gadget.wellFormed
    gadget.boundaryCount_eq

/-- The oriented insertion produces valid half-edge tables. -/
theorem insertedShape_wellFormed {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (gadget :
      OrderedGadget R domainCardinality (host.shape.arity removed)) :
    (host.insertedShape removed gadget).WellFormed :=
  host.shape.substituteReversedBoundary_wellFormed
    host.wellFormed removed gadget.shape gadget.wellFormed
    gadget.boundaryCount_eq

/-- Insertion retains the host's ordered external-port count. -/
@[simp]
theorem insertedShape_boundaryCount {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (gadget :
      OrderedGadget R domainCardinality (host.shape.arity removed)) :
    (host.insertedShape removed gadget).boundaryCount = n := by
  rw [insertedShape, ShapeCode.substituteReversedBoundary_boundaryCount]
  exact host.boundaryCount_eq

/-- Exactly one host vertex is removed and all gadget vertices survive. -/
@[simp]
theorem insertedShape_vertexCount {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (gadget :
      OrderedGadget R domainCardinality (host.shape.arity removed)) :
    (host.insertedShape removed gadget).vertexCount =
      (host.shape.vertexCount - 1) + gadget.shape.vertexCount := by
  exact ShapeCode.substituteReversedBoundary_vertexCount
    host.shape host.wellFormed removed
    gadget.shape gadget.wellFormed gadget.boundaryCount_eq

/-- Every interface wire consumes two flags. -/
@[simp]
theorem insertedShape_flagCount {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (gadget :
      OrderedGadget R domainCardinality (host.shape.arity removed)) :
    (host.insertedShape removed gadget).flag_count =
      host.shape.flag_count + gadget.shape.flag_count -
        2 * host.shape.arity removed := by
  exact ShapeCode.substituteReversedBoundary_flagCount
    host.shape host.wellFormed removed
    gadget.shape gadget.wellFormed gadget.boundaryCount_eq

/-- The full inserted gadget: surviving host vertices and all gadget
vertices carry their original ordered tensors. -/
noncomputable def insertVertex {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (gadget :
      OrderedGadget R domainCardinality (host.shape.arity removed)) :
    OrderedGadget R domainCardinality n where
  shape := host.insertedShape removed gadget
  boundaryCount_eq := host.insertedShape_boundaryCount removed gadget
  wellFormed := host.insertedShape_wellFormed removed gadget
  signature :=
    ShapeCode.substituteReversedBoundarySignature
      host.shape host.wellFormed host.signature removed
      gadget.shape gadget.wellFormed gadget.signature
      gadget.boundaryCount_eq

/-- Inserting a gadget at a vertex gives the inserted shape. -/
@[simp]
theorem insertVertex_shape {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (gadget :
      OrderedGadget R domainCardinality (host.shape.arity removed)) :
    (host.insertVertex removed gadget).shape =
      host.insertedShape removed gadget :=
  rfl

/-- Inserting a gadget at a vertex gives the host flags plus the gadget flags minus twice the arity
    of the removed vertex. -/
@[simp]
theorem insertVertex_flagCount {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (gadget :
      OrderedGadget R domainCardinality (host.shape.arity removed)) :
    (host.insertVertex removed gadget).shape.flag_count =
      host.shape.flag_count + gadget.shape.flag_count -
        2 * host.shape.arity removed :=
  host.insertedShape_flagCount removed gadget

/-- Inserting a gadget at a vertex gives the host vertices other than the removed one plus the
    gadget vertices. -/
@[simp]
theorem insertVertex_vertexCount {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (gadget :
      OrderedGadget R domainCardinality (host.shape.arity removed)) :
    (host.insertVertex removed gadget).shape.vertexCount =
      (host.shape.vertexCount - 1) + gadget.shape.vertexCount :=
  host.insertedShape_vertexCount removed gadget

end SymPlGH.Diagram.OrderedGadget
