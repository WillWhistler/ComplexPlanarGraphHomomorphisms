module

public import SymPlGH.Diagram.OrderedGadget
public import SymPlGH.Diagram.HalfEdgeCircles

/-!
# Removing free circles from ordered gadgets

The circle counter is independent of all finite port and signature
tables. Its entire contribution to an open value is a scalar factor.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

/-- Keep the ordered gadget's physical tables and signatures, setting
only its independent free-circle count to zero. -/
def withoutCircles {R : Type} {d n : ℕ}
    (gadget : OrderedGadget R d n) : OrderedGadget R d n where
  shape := { gadget.shape with circles := 0 }
  boundaryCount_eq := gadget.boundaryCount_eq
  wellFormed := {
    pairing_involutive := gadget.wellFormed.pairing_involutive
    pairing_fixedPointFree := gadget.wellFormed.pairing_fixedPointFree
    attach_portFlag := gadget.wellFormed.attach_portFlag
    portFlag_injective := gadget.wellFormed.portFlag_injective
    portFlag_complete := gadget.wellFormed.portFlag_complete
    attach_boundaryFlag := gadget.wellFormed.attach_boundaryFlag
    boundaryFlag_complete := gadget.wellFormed.boundaryFlag_complete }
  signature := gadget.signature

/-- Free circles act by the domain-size scalar on every boundary
entry. -/
theorem evaluate_eq_circleFactor
    {R : Type} [CommSemiring R] {d n : ℕ}
    (gadget : OrderedGadget R d n)
    (assignment : Fin n → Fin d) :
    gadget.evaluate assignment =
      (d : R) ^ gadget.shape.circles *
        gadget.withoutCircles.evaluate assignment := by
  exact HalfEdge.evaluate_eq_circleFactor
    (gadget.shape.denote gadget.wellFormed gadget.signature)
    (assignment ∘ gadget.boundaryEquiv)

end SymPlGH.Diagram.OrderedGadget
