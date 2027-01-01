module

public import SymPlGH.Complexity.Structured.RationalCupClearedRowsProgram
public import SymPlGH.Core.Finite.FiniteOrderedCupPairing
public import SymPlGH.Core.Rational.RationalRowDenominatorClearing
/-!
# Finite cup rows and their source-paid printout

For a supplied finite cocycle basis, its framed vectors and the
ordered triangle edge indices have an exact rowwise interpretation
as the cup matrix used in the rational-system equivalence theorem.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open SymPlGH.Core

variable {e t ι : ℕ}
variable (K : FiniteOrderedTriangleEdges (Fin e) (Fin t))
variable (b : Module.Basis (Fin ι) ℚ K.oneCocycles)

/-- The supplied basis vector as a physical edge-coordinate word. -/
noncomputable def finiteCupBasisVector (i : Fin ι) : List ℚ :=
  List.ofFn fun edge : Fin e => (b i).1 edge

/-- The coordinate at an edge of the `i`-th basis cup vector is the edge entry of the `i`-th basis
    element. -/
@[simp] theorem finiteCupBasisVector_coordinate
    (i : Fin ι) (edge : Fin e) :
    rationalCupCoordinate (finiteCupBasisVector K b i) edge.val =
      (b i).1 edge := by
  simp [rationalCupCoordinate, finiteCupBasisVector]

end SymPlGH.Bridge
