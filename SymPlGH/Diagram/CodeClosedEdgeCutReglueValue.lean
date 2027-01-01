module

public import SymPlGH.Diagram.CodeClosedEdgeCutRegluePairing
public import SymPlGH.Diagram.CodeGlueDenotation
/-!
# Closed-edge cut and re-glue value

Contracting the two exposed ends of a cut edge gives the exact scalar
of the original closed code. The proof uses the numeric shape equality,
so it also accounts for loop edges and free circles.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode
open SymPlGH.Diagram.HalfEdge
open scoped BigOperators
private theorem evaluate_eq_of_shape_eq
    {R : Type} {d : ℕ} [CommSemiring R]
    {first second : ShapeCode} (hshape : first = second)
    (hfirst : first.WellFormed) (hsecond : second.WellFormed)
    (sigFirst : (v : Fin first.vertexCount) → Signature R d (first.arity v))
    (sigSecond : (v : Fin second.vertexCount) → Signature R d (second.arity v))
    (hsig : HEq sigFirst sigSecond)
    (assignFirst : Fin first.boundaryCount → Fin d)
    (assignSecond : Fin second.boundaryCount → Fin d)
    (hassign : HEq assignFirst assignSecond) :
    (first.denote hfirst sigFirst).evaluate assignFirst =
      (second.denote hsecond sigSecond).evaluate assignSecond := by
  cases hshape
  cases hsig
  cases hassign
  rfl
end SymPlGH.Diagram.ShapeCode
