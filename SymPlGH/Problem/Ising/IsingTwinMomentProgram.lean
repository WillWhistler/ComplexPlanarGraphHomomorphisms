module

public import SymPlGH.Problem.Ising.IsingCharacterCoordinates
public import PlanarHom.FixedFieldArithmeticMachines
public import PlanarHom.ColoringEmitterStepMachines
public import PlanarHom.FixedPowerMachines
public import PlanarHom.FixedVectorMachines
public import PlanarHom.FixedFieldPolynomialMachines

/-!
# Exact twin-moment values for Ising-grid fields

The fixed tables `alpha` and `zeta` are problem data. The varying
degree and unary multiplicities are supplied in unary. Fixed sums and
products of their powers compute the twin moment at any fixed cube
colour, including zeros and the `0^0 = 1` convention.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open PairProjectionMachines
open scoped BigOperators

/-- The bit encoding of twin-moment requests. -/
abbrev isingTwinMomentEncoding (fieldCount : ℕ) :=
  BitEncoding.unaryNat.prod
    (BitEncoding.unaryNat.vector fieldCount)

end SymPlGH.GHStatement
