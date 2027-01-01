module

public import SymPlGH.Problem.BooleanCSPProductTypeSemantics
public import SymPlGH.Core.Boolean.BooleanParityCutFiberCardinality

/-!
# Scalar parity-product Boolean CSP values

If every product-type unary factor is one, all satisfying assignments
have the same scalar weight. Once the binary factors are identified
with a finite endpoint cut-map fibre, their number is either zero or
two to the number of endpoint components. The cut identification is
an explicit hypothesis here.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open scoped BigOperators Classical
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Core

variable {K E : Type*} [CommSemiring K] [Fintype E]
    (problem : WeightedInstance K 2)
    (data : ProductTypeFactorization problem)
    (source target : E → problem.Variable)
    (rhs : E → ZMod 2)

/-- Coordinatewise identification of Boolean colours with `ZMod 2`. -/
def booleanColourZModEquiv :
    (problem.Variable → Fin 2) ≃
      (problem.Variable → ZMod 2) :=
  Equiv.piCongrRight fun _ => (ZMod.finEquiv 2).toEquiv

end SymPlGH.Problem.CSP
