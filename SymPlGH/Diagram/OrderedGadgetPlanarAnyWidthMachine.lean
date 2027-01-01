module

public import SymPlGH.Diagram.OrderedGadgetAnyWidthScalarMachine
public import SymPlGH.Diagram.OrderedGadgetAdjacentPairMachine

/-!
# Polynomial-time operations on planar gadgets of arbitrary width

The uniform machines accept typed gadgets whose widths are recovered
from the serialized shape. This module packages componentwise outer-planarity
as an erased proof on those gadgets. Rotation, juxtaposition, scalar scaling,
and certified adjacent pair closure return a planar gadget directly, so they
can be composed while retaining the geometric invariant. Each machine uses
the exact bytes and polynomial bounds of its underlying unrestricted machine.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {R : Type} {d : ℕ}

/-- A width-carrying gadget with a proof of componentwise outer-planarity. -/
def PlanarAnyWidthGadget (R : Type) (d : ℕ) :=
  {gadget : AnyWidthGadget R d // gadget.IsComponentwiseOuterPlane}

/-- The planarity proof is absent from the gadget's binary code. -/
noncomputable def planarAnyWidthGadgetBitEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    BitEncoding (PlanarAnyWidthGadget R d) :=
  BitEncoding.restrict
    (anyWidthGadgetBitEncoding signatureEncoding)
    AnyWidthGadget.IsComponentwiseOuterPlane

/-- Cyclically rotate the boundary of a certified planar gadget. -/
def PlanarAnyWidthGadget.rotate
    (gadget : PlanarAnyWidthGadget R d) :
    PlanarAnyWidthGadget R d :=
  ⟨gadget.val.rotate,
    gadget.val.rotate_isComponentwiseOuterPlane gadget.property⟩

/-- Place two certified planar gadgets side by side. -/
def PlanarAnyWidthGadget.juxtapose
    (first second : PlanarAnyWidthGadget R d) :
    PlanarAnyWidthGadget R d :=
  ⟨first.val.juxtapose second.val,
    AnyWidthGadget.juxtapose_isComponentwiseOuterPlane
      first.val second.val first.property second.property⟩

/-- Attach a scalar vertex while retaining the planarity certificate. -/
def PlanarAnyWidthGadget.scale
    (gadget : PlanarAnyWidthGadget R d) (value : R) :
    PlanarAnyWidthGadget R d :=
  ⟨gadget.val.scale value,
    gadget.val.scale_isComponentwiseOuterPlane value gadget.property⟩

/-- A safe adjacent closure request whose input gadget is planar. -/
def PlanarAdjacentPairClosureRequest (R : Type) (d : ℕ) :=
  {request : AnyWidthAdjacentPairClosureRequest R d //
    request.val.2.val.1.IsComponentwiseOuterPlane}

/-- Closing an adjacent pair returns a certified planar gadget. -/
def PlanarAdjacentPairClosureRequest.close
    (request : PlanarAdjacentPairClosureRequest R d) :
    PlanarAnyWidthGadget R d :=
  ⟨request.val.close,
    request.val.close_isComponentwiseOuterPlane request.property⟩

end SymPlGH.Diagram.OrderedGadget
