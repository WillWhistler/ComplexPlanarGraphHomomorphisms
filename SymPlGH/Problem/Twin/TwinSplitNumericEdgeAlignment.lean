module

public import SymPlGH.Problem.Twin.TwinSplitNumericCodeSize
public import PlanarHom.FisherNumericEnumeration
public import SymPlGH.Problem.Twin.TwinSplitNumberedGraph
public import SymPlGH.Statement.FiniteGraphCode
public import SymPlGH.Statement.EncodingSize
public import SymPlGH.Statement.PlanarCountingEncodingProperties
public import SymPlGH.Problem.Planar.PlanarHomMixedComparison
/-!
# Typed edge occurrences behind the numeric twin-splitting code

The numeric address is the explicit image of the physical edge-end package
vertex. Edge entries below retain their typed occurrence before serialization.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.FisherNumericEnumeration

/-- All physical package vertices in increasing numeric-address order. -/
def twinNumericTypedVertexSlots (m : ℕ)
    (package : TwinMomentPackage) :
    List (TwinExpandedVertex (E := Fin m) package) :=
  (List.finRange ((m * 2) *
      (package.evenDegrees.length + 1))).map
    (twinNumericPortEquiv m package).symm

/-- The typed vertex slot list has `2m` times the package length plus one entries. -/
@[simp] theorem twinNumericTypedVertexSlots_length
    (m : ℕ) (package : TwinMomentPackage) :
    (twinNumericTypedVertexSlots m package).length =
      (m * 2) * (package.evenDegrees.length + 1) := by
  simp [twinNumericTypedVertexSlots]

end SymPlGH.GHStatement
