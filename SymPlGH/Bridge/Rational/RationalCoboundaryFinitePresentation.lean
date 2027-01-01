module

public import SymPlGH.Complexity.Structured.RationalCoboundaryRowsProgram
public import SymPlGH.Core.Finite.FiniteOrderedCupConstraintRank

/-!
# Finite ordered coboundary matrix

The source-paid triangle-row machine prints the matrix of the
ordered one-cochain coboundary when edge and triangle labels are
finite zero-based indices. A supplied rational cocycle basis can
then be checked against these exact rows.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open scoped BigOperators

variable {e t : ℕ}
variable (K : FiniteOrderedTriangleEdges (Fin e) (Fin t))

/-- Ordered edge indices for every supplied triangle. -/
def finiteCoboundaryTriangleWord :
    List ((ℕ × ℕ) × ℕ) :=
  List.ofFn fun triangle : Fin t =>
    (((K.edge01 triangle).val, (K.edge12 triangle).val),
      (K.edge02 triangle).val)

/-- The physical edge markers pay for the exact number of matrix
columns independently of the binary edge count. -/
def finiteCoboundaryEdgeMarkers : List Unit :=
  List.replicate e ()

end SymPlGH.Bridge
