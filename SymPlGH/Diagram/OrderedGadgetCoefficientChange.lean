module

public import SymPlGH.Diagram.OrderedGadget
public import SymPlGH.Diagram.CodeCoefficientChange
public import SymPlGH.Diagram.OrderedGadgetRotation

/-!
# Coefficient change for typed ordered gadgets

An ordered gadget can be interpreted over another coefficient semiring by
mapping every vertex tensor. Its shape, cyclic boundary order, planarity
predicate and structural size are unchanged. Evaluation commutes with the
homomorphism, including nullary gadgets and empty domains.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

variable {R S : Type} [CommSemiring R] [CommSemiring S]
variable {domainCardinality boundaryCount : ℕ}

/-- Map every vertex tensor through a semiring homomorphism, retaining the
exact shape and boundary order. -/
def mapCoefficients (f : R →+* S)
    (gadget : OrderedGadget R domainCardinality boundaryCount) :
    OrderedGadget S domainCardinality boundaryCount where
  shape := gadget.shape
  boundaryCount_eq := gadget.boundaryCount_eq
  wellFormed := gadget.wellFormed
  signature vertex values := f (gadget.signature vertex values)

/-- Mapping the coefficients keeps the shape. -/
@[simp]
theorem mapCoefficients_shape (f : R →+* S)
    (gadget : OrderedGadget R domainCardinality boundaryCount) :
    (gadget.mapCoefficients f).shape = gadget.shape :=
  rfl

/-- Mapping the coefficients keeps the item count. -/
@[simp]
theorem mapCoefficients_itemCount (f : R →+* S)
    (gadget : OrderedGadget R domainCardinality boundaryCount) :
    (gadget.mapCoefficients f).itemCount = gadget.itemCount :=
  rfl

/-- Changing coefficients does not affect componentwise outer planarity. -/
theorem mapCoefficients_isComponentwiseOuterPlane_iff
    (f : R →+* S)
    (gadget : OrderedGadget R domainCardinality boundaryCount) :
    (gadget.mapCoefficients f).IsComponentwiseOuterPlane ↔
      gadget.IsComponentwiseOuterPlane := by
  rfl

/-- Evaluating after coefficient change maps the original exact tensor
value, including its free-circle factor. -/
theorem evaluate_mapCoefficients
    (f : R →+* S)
    (gadget : OrderedGadget R domainCardinality boundaryCount)
    (assignment : Fin boundaryCount → Domain domainCardinality) :
    (gadget.mapCoefficients f).evaluate assignment =
      f (gadget.evaluate assignment) := by
  exact ShapeCode.evaluate_mapCoefficients f
    gadget.shape gadget.wellFormed gadget.signature
    (assignment ∘ gadget.boundaryEquiv)

end SymPlGH.Diagram.OrderedGadget
