module

public import SymPlGH.Core.GaussianBorderedAuxiliaryDependence

/-!
# Ordinary Boolean matchgate charts

An ordinary Boolean wire has two basis states but no Koszul parity in
the Holant sum. This chart records the local bordered-Pfaffian table
equation directly on the ordered Boolean ports. The auxiliary modes
are algebraic coordinates of the chart, not extra wire sorts or actual
gadget vertices. One chart may represent an even, odd, or singular
matchgate tensor.

The global sign-correct planar Pfaffian assembly is proved in
`GaussianOrdinaryCorrectedAssembly`. A common holographic basis
change is a separate resource.
-/

@[expose] public section

namespace SymPlGH.Core.Gaussian

open SymPlGH.Statement
open SymPlGH.Algorithm.Pfaffian

/-- The occupied ports of one ordinary Boolean assignment. -/
def occupiedBooleanPorts {n : ℕ}
    (assignment : Fin n → Fin 2) : Finset (Fin n) :=
  Finset.univ.filter fun port => assignment port = 1

/-- A supplied bordered Gaussian table in one fixed ordinary Boolean
basis, with the physical port order used for its Pfaffian minors. -/
structure OrdinaryBorderedMatchgateChart
    (P : Presentation 2) (s : Signature P.K 2) where
  auxiliaryCount : ℕ
  scalar : P.K
  quadratic : Matrix (Fin s.arity) (Fin s.arity) P.K
  skew : ∀ i j, quadratic j i = -quadratic i j
  linear : Fin s.arity → Fin auxiliaryCount → P.K
  coefficients : ∀ assignment : Fin s.arity → Fin 2,
    s.table assignment =
      borderedGaussianCoefficient scalar quadratic linear
        (occupiedBooleanPorts assignment)

/-- The chart enforces its claimed fermion-number parity on every
ordinary table coefficient, even though the wire itself is ungraded. -/
theorem OrdinaryBorderedMatchgateChart.table_zero_of_wrong_parity
    {P : Presentation 2} {s : Signature P.K 2}
    (chart : OrdinaryBorderedMatchgateChart P s)
    (assignment : Fin s.arity → Fin 2)
    (hwrong :
      ((occupiedBooleanPorts assignment).card +
        chart.auxiliaryCount) % 2 = 1) :
    s.table assignment = 0 := by
  rw [chart.coefficients assignment]
  simp [borderedGaussianCoefficient, hwrong]

/-- A whole ordinary palette has one supplied chart for every actual
signature in the same Boolean basis and the same ordered-port
convention. The charts need not be independently recognizable. -/
structure OrdinaryBorderedMatchgatePalette
    (P : Presentation 2) where
  left : ∀ i : Fin P.palette.left.length,
    OrdinaryBorderedMatchgateChart P (P.palette.left.get i)
  right : ∀ i : Fin P.palette.right.length,
    OrdinaryBorderedMatchgateChart P (P.palette.right.get i)

end SymPlGH.Core.Gaussian
