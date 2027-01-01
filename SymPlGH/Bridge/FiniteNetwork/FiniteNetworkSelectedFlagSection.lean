module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkMapCornerIncidence
public import SymPlGH.Algorithm.Pfaffian.FiniteFaceIdentifiers
public import SymPlGH.Core.Finite.FiniteOrderedCupCoboundary
public import SymPlGH.Core.Finite.FiniteOrderedCupMap

/-!
# The physical flag section of a finite network map

The section has one triangle for each physical wire-end/face-side
flag. Its vertices are occurrences, wires, and face orbits. A coherent
choice of one local tuple per occurrence maps this ordered triangle
data into the full tuple-labelled flag complex.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core SymPlGH.Source

variable {v wires n labels : ℕ}
variable {map : MapCode}
variable {D : FiniteNetworkBasicLP v wires n labels}

namespace FiniteNetworkMapPresentation

variable (P : FiniteNetworkMapPresentation map D)

/-- Local legs, wire sides, and face corners. -/
abbrev sectionEdge :=
  (Fin wires × Bool) ⊕ ((Fin wires × Bool) ⊕ Fin map.dartCount)

/-- One triangle per physical flag slot. -/
abbrev sectionTriangle := FiniteNetworkFlagSlot wires

/-- Ordered incidence of the physical flag section. -/
noncomputable def sectionEdges :
    FiniteOrderedTriangleEdges
      (sectionEdge (wires := wires) (map := map))
      (sectionTriangle (wires := wires)) where
  edge01 := fun slot => Sum.inl (slot.1, slot.2.1)
  edge12 := fun slot => Sum.inr (Sum.inl (slot.1, slot.2.2))
  edge02 := fun slot => Sum.inr (Sum.inr
    (P.cornerIncidence.cornerOf slot))

end FiniteNetworkMapPresentation

end SymPlGH.Bridge
