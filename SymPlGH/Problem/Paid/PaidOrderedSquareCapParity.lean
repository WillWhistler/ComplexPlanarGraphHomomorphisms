module

public import SymPlGH.Problem.Source.SourceDomainMixedProductBatch
public import SymPlGH.Problem.Source.SourceSingleSideBatch
public import PlanarHom.PrescribedDomainColorTransport
public import SymPlGH.Problem.Paid.PaidCommonPositiveGridChart
public import SymPlGH.Problem.Actual.ActualBinaryEndpointLoops
public import SymPlGH.Problem.Actual.ActualBinaryProjectivePowers
public import SymPlGH.Core.Finite.FiniteProductInverseCompatibility
public import SymPlGH.Problem.SquareCapParitySandwich

@[expose] public section

attribute [local simp] Function.swap

/-!
# The parity obstruction on the paid original component

The two-label query pays the strict home chord and its
cap. A positive sandwich and the old-field normalization recover
the original cube product chart without a translation hypothesis.
-/

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.HomogeneousSourceOrientation PlanarHom.TypedBipartiteContext
open PlanarHom.FiniteLanguageAliases SymPlGH.Reduction.Exact
open PlanarHom.Boolean (Cube tensor xor)
open scoped Classical BigOperators Matrix

variable {I : Type} [Fintype I] {d hostSize : ℕ}

end SymPlGH.TwoSorted
