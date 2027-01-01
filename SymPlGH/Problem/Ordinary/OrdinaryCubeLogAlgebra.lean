module

public import SymPlGH.Core.AffineEntrywiseLogSpace
public import SymPlGH.Core.LogSeriesUniformRowAlgebra
public import SymPlGH.Problem.ExactBinaryFrameOperations
public import SymPlGH.Core.AffinePolynomialInfiniteGrid
public import SymPlGH.Problem.Tied.TiedIsingLogParameters
public import Mathlib.Algebra.Module.Submodule.Union
public import SymPlGH.Problem.SymmetricUnaryPayment
public import SymPlGH.Core.PositivePowerPolynomialIrreducible
public import SymPlGH.Problem.SymmetricPositiveBinaryPayment
public import SymPlGH.Problem.Graph.GraphConjugateTables
public import SymPlGH.Core.AffinePolynomialTopology
public import Mathlib.Algebra.Polynomial.Roots
public import SymPlGH.Problem.AllOnesFrameComponent
public import SymPlGH.Problem.AllOnesComponentGenerators
public import SymPlGH.Problem.Twin.TwinSplitMomentGauge
public import SymPlGH.Core.Finite.FiniteRootOfUnityNumberField

@[expose] public section

attribute [local simp] Function.swap

/-!
# Logarithmic matrix algebra of the original physical component

Ordinary graph series survives the common cube quotient. The
rooted cap law gives common row sums on each positive exponential.
The logarithmic space is therefore closed under multiplication.
-/

noncomputable section

namespace SymPlGH.GHStatement

open SymPlGH SymPlGH.TwoSorted
open PlanarHom.Boolean (Cube)
open scoped Classical Matrix BigOperators

variable {q k d : ℕ} (P : Presentation q) (e : Fin q ≃ Fin k × Cube d)

namespace TwinSplitDatum

variable {P} {m : ℕ} (D : TwinSplitDatum P m) [Nonempty (Fin q)]

end TwinSplitDatum

end SymPlGH.GHStatement
