module

public import SymPlGH.Problem.Ising.IsingEdgePolynomial
public import SymPlGH.Problem.Planar.PlanarHomFPFinal
public import SymPlGH.Problem.GHPottsRationalPresentation
public import PlanarHom.FKTIsingTractability
public import PlanarHom.MixedColorProblemEquivalence
public import PlanarHom.MaterializedPolynomialInterpolationMachines

/-!
# Exact interpolation of algebraic Ising weights

For a plane graph with `m` edge occurrences, the `m + 1` rational
weight-two parallel-edge values are sufficient to recover its Ising
value at any weight in the supplied exact field. This is the semantic
identity used by the costed evaluator.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity

local instance (K : Type) : DecidableEq K := Classical.decEq K

/-- The geometrically spaced interpolation nodes inside an exact field. -/
def isingParallelNode
    (field : ExactFieldPresentation) (index : ℕ) : field.K :=
  (algebraMap ℚ field.K) ((2 : ℚ) ^ index)

/-- The ising parallel node is injective. -/
theorem isingParallelNode_injective
    (field : ExactFieldPresentation) :
    Function.Injective (isingParallelNode field) := by
  intro first second h
  have hrational :
      (2 : ℚ) ^ first = (2 : ℚ) ^ second :=
    (algebraMap ℚ field.K).injective h
  have hnatural :
      (2 : ℕ) ^ first = (2 : ℕ) ^ second := by
    exact_mod_cast hrational
  exact Nat.pow_right_injective (by omega) hnatural

end SymPlGH.GHStatement
