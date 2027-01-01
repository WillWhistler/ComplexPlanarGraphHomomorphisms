module

public import SymPlGH.Core.AffineEntrywiseLogSpace
public import SymPlGH.Core.PositiveLaurentChartDensity
public import SymPlGH.Core.PositiveAffineTorusRelation
public import SymPlGH.Core.Finite.FiniteRootOfUnityNumberField
public import SymPlGH.Problem.ExactBinaryFrameOperations
public import SymPlGH.Core.AffinePolynomialInfiniteGrid
public import SymPlGH.Problem.AllOnesPositiveRationalDensity

@[expose] public section

attribute [local simp] Function.swap

/-!
# Symmetric positive samples of the ordinary component

The positive real square root belongs to the same affine
Hadamard component by real scalar multiplication of its
entrywise logarithm. Symmetrizing the dense rational points
then approximates every positive real symmetric test.
-/

noncomputable section

namespace SymPlGH.GHStatement

open SymPlGH SymPlGH.TwoSorted MvPolynomial
open scoped Classical Matrix

variable {q : ℕ} (P : Presentation q)

end SymPlGH.GHStatement
