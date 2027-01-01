module

public import SymPlGH.Problem.AllOnesPositiveRationalDensity
public import SymPlGH.Problem.Positive.PositiveFullRankCubeSample
public import SymPlGH.Problem.Ising.IsingFanStateValue
public import SymPlGH.Problem.Ising.IsingBinaryFrame
public import SymPlGH.Problem.Ising.IsingGramDensity
public import SymPlGH.Core.PositiveIntegerPolynomialAvoidance

@[expose] public section

attribute [local simp] Function.swap

/-!
# Untied frames from positive rational classification

The symmetric classification is used only on positive rational
tables in the all-ones component. Positive integer product probes
recover both the strict reference kernel and the full product locus.
-/

noncomputable section

namespace SymPlGH.IsingProbes

open PlanarHom.Boolean (Cube tensor W)
open PlanarHom.Structures
open SymPlGH.TwoSorted SymPlGH
open scoped Classical Matrix

variable {K : Type} [Field K] [CharZero K] {d : ℕ}

end SymPlGH.IsingProbes
