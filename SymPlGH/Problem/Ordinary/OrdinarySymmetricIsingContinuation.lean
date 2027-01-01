module

public import SymPlGH.Problem.Ordinary.OrdinarySymmetricRealDensity
public import SymPlGH.Core.PositiveLaurentChartDensity
public import SymPlGH.Core.PositiveAffineTorusRelation
public import SymPlGH.Core.Finite.FiniteRootOfUnityNumberField
public import SymPlGH.Problem.ExactBinaryFrameOperations
public import SymPlGH.Core.AffinePolynomialInfiniteGrid
public import SymPlGH.Problem.AllOnesPositiveRationalDensity
public import SymPlGH.Problem.Ordinary.OrdinaryPositiveChartFibres

@[expose] public section

attribute [local simp] Function.swap

/-!
# Positive real symmetric form in the fixed physical chart

The chart equations are monomial equalities. The positive
rational symmetric tests satisfy them, hence every positive
real symmetric table of the same component satisfies them.
-/

noncomputable section

namespace SymPlGH.GHStatement

open SymPlGH SymPlGH.TwoSorted MvPolynomial
open PlanarHom.Boolean (Cube tensor tensor_diag tensor_unitBit unitBit W)
open scoped Matrix Classical BigOperators

variable {q k d : ℕ} (P : Presentation q) [Nonempty (Fin q)]
variable (e : Fin q ≃ Fin k × Cube d)

end SymPlGH.GHStatement
