module

public import SymPlGH.Problem.Ising.IsingParallelInterpolation
public import SymPlGH.Problem.ParallelMixedCode
public import PlanarHom.ProperColoringNaturalReduction
public import PlanarHom.FixedPowerMachines
public import PlanarHom.GraphInterpolationQueries
public import PlanarHom.MaterializedPolynomialInterpolationMachines

/-!
# Physical interpolation tables for exact Ising weights

Each row makes one planar parallel-edge query to the fixed rational
Fisher/FKT evaluator, embeds the answer into the target field and computes
the corresponding power of two. The unary cap is the number of rows, so
the input, intermediate and output words have polynomial bounds.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open PairProjectionMachines

local instance (K : Type) : DecidableEq K := Classical.decEq K

private abbrev rowContext :=
  (BitEncoding.unaryNat.prod MixedCode.encoding).prod BitEncoding.nat

private abbrev rationalBasis :=
  PlanarHom.ProperColoringPottsReduction.rationalBasis

/-- One fixed rational FKT evaluation, with the single rational coordinate
extracted from its source field code. -/
theorem fp_rationalIsingTwo_raw :
    FP MixedCode.encoding BitEncoding.rat
      (PlanarHom.FKTIsingMachines.value (2 : ℚ)) :=
  (PlanarHom.FKTIsingMachines.fp_value_core rationalBasis (2 : ℚ)).comp
    PlanarHom.ProperColoringPottsReduction.fp_rationalValue

end SymPlGH.GHStatement
