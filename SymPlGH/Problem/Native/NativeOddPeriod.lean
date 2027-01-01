module

public import SymPlGH.Problem.PoweredColumnCycle
public import SymPlGH.Problem.TwoSorted.TwoSortedPhysicalBoundary
public import SymPlGH.Problem.PhasedCoreNativeSchur
public import PlanarHom.PlanarGadgetInsertion
public import SymPlGH.Problem.UniformOrthogonalHadamardBlowup
public import SymPlGH.Core.ComplexGramEquality
public import SymPlGH.Core.DiagonalScalarConeConstantModulus
public import SymPlGH.Problem.Native.NativePrimaryBlowupCharacter
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.Analysis.Complex.Basic
public import SymPlGH.Problem.HadamardBlowupRows
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import SymPlGH.Problem.DephasedPrimaryTensor
public import Mathlib.Algebra.GCDMonoid.FinsetLemmas
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.ModEq
/-!
# The public branch for an odd torsion period

On the native nonhard branch the Gram and cap tests construct the
class charts at each primary exponent. The CRT reconstruction then
applies to the original square interaction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement
open scoped BigOperators Matrix

variable {F : ExactFieldPresentation} {q c d : ℕ}
variable [Nonempty (crossDomains q q 0)] [Nonempty (crossDomains q q 1)]

end SymPlGH.TwoSorted.TwinPhaseCompletionData
