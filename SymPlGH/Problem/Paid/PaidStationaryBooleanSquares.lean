module

public import SymPlGH.Problem.Paid.PaidStationaryHomePalette
public import SymPlGH.Problem.Paid.PaidOrderedSquareCapParity
public import SymPlGH.Problem.DoubleDiamondStochastic
public import SymPlGH.Core.Matrix.MatrixStochasticSpectralLimit
public import SymPlGH.Core.Matrix.MatrixClassAverageRange
public import SymPlGH.Problem.DoubleDiamondStationaryFrame
public import PlanarHom.Boolean
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecificLimits.Normed
public import SymPlGH.Problem.Paid.PaidRatioFirstPinchedAtlas
public import SymPlGH.Problem.OppositeDiamondSupportBound
public import SymPlGH.Problem.Tied.TiedBinaryKernel
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

attribute [local simp] Function.swap

/-!
# Boolean cross ratios of each original stationary cell

The same fixed stationary operator gives the parity of the actual
anchored phase vectors. Their squares therefore have an all-bit
period in the paid cap. In the common strict home chart this
forces equality in each original squared-column correlation.
-/

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData.PaidQuotientPump

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement
open PlanarHom.Boolean (Cube tensor xor)
open Matrix
open scoped BigOperators Classical Matrix

variable {F : ExactFieldPresentation} {l r q : ℕ}
variable {D : TwinPhaseCompletionData F l r q q} {tag : Fin 2}

end SymPlGH.TwoSorted.TwinPhaseCompletionData.PaidQuotientPump
