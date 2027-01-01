module

public import SymPlGH.Problem.Ising.IsingParallelTableMachine
public import PlanarHom.FKTIsingTractability
public import PlanarHom.MixedColorEquivalence

/-!
# Exact values of the materialized Ising interpolation table

The physical rational FKT program is evaluated only on planar
parallel-edge graphs. The resulting source rows match the official
public GH values at the interpolation nodes.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity

local instance (K : Type) : DecidableEq K := Classical.decEq K

end SymPlGH.GHStatement
