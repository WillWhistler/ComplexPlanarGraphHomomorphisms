module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedGraphMatchgateParity
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPUnaryMatchgateChart
public import SymPlGH.Core.GaussianBorderedChart
public import SymPlGH.Algorithm.Pfaffian.FinFour
public import SymPlGH.Algorithm.Pfaffian.PivotClearClosedForm
public import SymPlGH.Algorithm.Pfaffian.BlockDiagonalProduct
public import SymPlGH.Algorithm.Pfaffian.GeneralRowAddition
public import SymPlGH.Core.GaussianBorderedRegularRecovery
/-!
# Exact graph-to-chart bridge for at most two ordered external ports

For zero, one, or two external ports, the general matching parity
theorem is also sufficient for a bordered chart. This uses the
complete unary and binary parity-to-chart theorems and
allows arbitrary finite weighted internal graphs, including parallel
edges and singular tables. No planarity hypothesis is needed.

The arity-three case is not treated here, although parity alone is
still sufficient at that arity. From four ports onward parity alone
is insufficient: the general graph-to-chart endpoint additionally
needs the ordered matchgate identities and their bordered-Pfaffian
representation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem
open SymPlGH.Core.CaiFu SymPlGH.Core.Gaussian
open scoped Classical BigOperators

namespace OrderedOpenWeightedGraph

/-- The signature of a graph on its existing ordered external ports,
with bit one deleting the corresponding external vertex. -/
noncomputable def toSignature
    (P : Presentation 2) {n m e : ℕ}
    (graph : OrderedOpenWeightedGraph P.K n m e) :
    SymPlGH.Statement.Signature P.K 2 where
  arity := n
  table := graph.signature

end OrderedOpenWeightedGraph

/-- Overall scalar multiplication of an ordered ordinary signature.
The arity and port order are unchanged. -/
def scaledOrdinarySignature
    (P : Presentation 2)
    (sig : SymPlGH.Statement.Signature P.K 2)
    (scale : P.K) :
    SymPlGH.Statement.Signature P.K 2 where
  arity := sig.arity
  table assignment := scale * sig.table assignment

/-- A bordered chart absorbs an arbitrary overall scalar in its
chart scalar, including scalar zero and singular charts. -/
noncomputable def OrdinaryBorderedMatchgateChart.scale
    {P : Presentation 2}
    {sig : SymPlGH.Statement.Signature P.K 2}
    (chart : OrdinaryBorderedMatchgateChart P sig)
    (scale : P.K) :
    OrdinaryBorderedMatchgateChart P
      (scaledOrdinarySignature P sig scale) where
  auxiliaryCount := chart.auxiliaryCount
  scalar := scale * chart.scalar
  quadratic := chart.quadratic
  skew := chart.skew
  linear := chart.linear
  coefficients := by
    intro assignment
    change Fin sig.arity → Fin 2 at assignment
    change scale * sig.table assignment =
      borderedGaussianCoefficient (scale * chart.scalar)
        chart.quadratic chart.linear
        (occupiedBooleanPorts assignment)
    rw [chart.coefficients]
    unfold borderedGaussianCoefficient
    split_ifs <;> ring

end SymPlGH.Bridge
