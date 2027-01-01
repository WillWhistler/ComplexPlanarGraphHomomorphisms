module

public import SymPlGH.Core.Finite.FiniteNetworkPairComplex
public import Mathlib.Tactic
/-!
# Numbered ordered triangles for a finite network pair complex

The rational cup machine takes consecutive edge and triangle indices.
Finite equivalences number the abstract labelled flag incidence
without changing its signed chain, coboundary, or cup pairing. This is
a semantic presentation; printing these numbers from an official
network code is a separate operation.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical BigOperators

variable {v wires n labels corners : ℕ}

namespace FiniteNetworkCornerIncidence

variable (D : FiniteNetworkBasicLP v wires n labels)
variable (I : FiniteNetworkCornerIncidence D corners)

/-- Number the finite labelled edges of the supplied flag complex. -/
noncomputable def edgeNumbering :
    FiniteNetworkFlagEdge wires n labels corners ≃
      Fin (Fintype.card
        (FiniteNetworkFlagEdge wires n labels corners)) :=
  Fintype.equivFin _

/-- Number exactly the admissible labelled flag triangles. -/
noncomputable def triangleNumbering :
    FiniteNetworkFlagTriangle D ≃
      Fin (Fintype.card (FiniteNetworkFlagTriangle D)) :=
  Fintype.equivFin _

/-- The ordered triangle incidence transported to consecutive edge
and triangle indices. -/
noncomputable def numberedTriangleEdges :
    FiniteOrderedTriangleEdges
      (Fin (Fintype.card
        (FiniteNetworkFlagEdge wires n labels corners)))
      (Fin (Fintype.card (FiniteNetworkFlagTriangle D))) where
  edge01 triangle :=
    edgeNumbering (wires := wires) (n := n)
      (labels := labels) (corners := corners)
      ((I.triangleEdges D).edge01
        ((triangleNumbering D).symm triangle))
  edge12 triangle :=
    edgeNumbering (wires := wires) (n := n)
      (labels := labels) (corners := corners)
      ((I.triangleEdges D).edge12
        ((triangleNumbering D).symm triangle))
  edge02 triangle :=
    edgeNumbering (wires := wires) (n := n)
      (labels := labels) (corners := corners)
      ((I.triangleEdges D).edge02
        ((triangleNumbering D).symm triangle))

/-- The original tuple variable attached to a numbered triangle. -/
noncomputable def numberedVariableOf
    (triangle : Fin (Fintype.card
      (FiniteNetworkFlagTriangle D))) : Fin n :=
  ((triangleNumbering D).symm triangle).1.2

/-- The physical orientation of the original flag triangle. -/
noncomputable def numberedSign
    (triangle : Fin (Fintype.card
      (FiniteNetworkFlagTriangle D))) : ℚ :=
  let slot := ((triangleNumbering D).symm triangle).1.1
  finiteNetworkFlagSign slot.2.1 slot.2.2

end FiniteNetworkCornerIncidence

end SymPlGH.Core
