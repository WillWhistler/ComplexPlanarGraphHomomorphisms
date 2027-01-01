module

public import SymPlGH.Diagram.OrderedGadgetCoefficientChange
public import SymPlGH.Diagram.OrderedGadgetFaceBalancedClosure

/-!
# Coefficient change and certified pair closure

Pair gluing only changes the finite shape and reindexes the remaining
vertex tensors. Consequently coefficient change commutes with pair gluing
as an equality of typed gadgets. The planarity and exact face-balance
certificates depend only on the shape, so they transport across a
semiring homomorphism without any new geometric argument.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

variable {R S : Type} [CommSemiring R] [CommSemiring S]
variable {d n : ℕ}

/-- A coefficient map retains the input-selected boundary width. -/
def AnyWidthGadget.mapCoefficients (f : R →+* S)
    (gadget : AnyWidthGadget R d) : AnyWidthGadget S d :=
  ⟨gadget.1, gadget.2.mapCoefficients f⟩

/-- The complete tensor of a variable-width gadget commutes with a
semiring homomorphism. -/
theorem AnyWidthGadget.evaluate_mapCoefficients (f : R →+* S)
    (gadget : AnyWidthGadget R d)
    (assignment : Fin gadget.1 → Domain d) :
    (gadget.mapCoefficients f).2.evaluate assignment =
      f (gadget.2.evaluate assignment) :=
  OrderedGadget.evaluate_mapCoefficients f gadget.2 assignment

/-- Map the gadget in a pair-closure request while retaining its selected
ports and erased distinctness proof. -/
def AnyWidthPairClosureRequest.mapCoefficients (f : R →+* S)
    (request : AnyWidthPairClosureRequest R d) :
    AnyWidthPairClosureRequest S d :=
  ⟨request.1,
    ⟨(request.2.val.1.mapCoefficients f, request.2.val.2),
      request.2.property⟩⟩

/-- The exact face-balance certificate of a request is purely geometric. -/
theorem AnyWidthPairClosureRequest.mapCoefficients_isFaceBalanced_iff
    (f : R →+* S)
    (request : AnyWidthPairClosureRequest R d) :
    (request.mapCoefficients f).IsFaceBalanced ↔
      request.IsFaceBalanced := by
  rfl

/-- Coefficient change commutes with an arbitrary-width pair closure. -/
theorem AnyWidthPairClosureRequest.close_mapCoefficients
    (f : R →+* S)
    (request : AnyWidthPairClosureRequest R d) :
    (request.mapCoefficients f).close =
      request.close.mapCoefficients f := by
  rfl

/-- Planarity is retained by coefficient change at input-selected width. -/
def PlanarAnyWidthGadget.mapCoefficients (f : R →+* S)
    (gadget : PlanarAnyWidthGadget R d) :
    PlanarAnyWidthGadget S d :=
  ⟨gadget.val.mapCoefficients f,
    (mapCoefficients_isComponentwiseOuterPlane_iff f gadget.val.2).mpr
      gadget.property⟩

/-- Both geometric proofs on a certified face-balanced request survive
coefficient change. Neither proof contributes to its encoded word. -/
def PlanarFaceBalancedPairClosureRequest.mapCoefficients
    (f : R →+* S)
    (request : PlanarFaceBalancedPairClosureRequest R d) :
    PlanarFaceBalancedPairClosureRequest S d :=
  ⟨request.val.mapCoefficients f,
    ⟨(mapCoefficients_isComponentwiseOuterPlane_iff f
      request.val.2.val.1).mpr request.property.1,
    (request.val.mapCoefficients_isFaceBalanced_iff f).mpr
      request.property.2⟩⟩

/-- Closing a certified planar request commutes exactly with changing
coefficients, including its proof-erased planarity certificate. -/
theorem PlanarFaceBalancedPairClosureRequest.close_mapCoefficients
    (f : R →+* S)
    (request : PlanarFaceBalancedPairClosureRequest R d) :
    (request.mapCoefficients f).close =
      request.close.mapCoefficients f := by
  apply Subtype.ext
  exact request.val.close_mapCoefficients f

end SymPlGH.Diagram.OrderedGadget
