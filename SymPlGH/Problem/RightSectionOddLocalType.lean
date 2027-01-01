module

public import SymPlGH.Problem.Ordered.OrderedMomentSplitWeights
public import SymPlGH.Problem.CycleKernelAlgebra
public import SymPlGH.Problem.ProductBoundaryFrame
public import SymPlGH.Problem.Native.NativeMomentTorsion
public import SymPlGH.Problem.Native.NativeOrientedUnaryTorsion
public import SymPlGH.Problem.NormalizedMomentRootResources
public import SymPlGH.Problem.NormalizedMomentBoundary
public import SymPlGH.Problem.Native.NativeQuotientClasses
public import SymPlGH.Problem.TwoSorted.TwoSortedTerminalRootProducts
public import SymPlGH.Problem.Primary.PrimarySectionFieldPairing
public import SymPlGH.Problem.Odd.OddFieldPrimePower
public import SymPlGH.Problem.Odd.OddFieldLocalBlock

/-!
# Local type from an original odd-coordinate section

A nonconstant odd part of a numbered right degree moment chooses
a legal odd-prime power and an exact normalization. The selected
paid section supplies the complement bundles, root period, and
finite raw frame used by the local strip insertion.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement SymPlGH
open scoped Classical BigOperators Matrix

variable {F : ExactFieldPresentation} {l r q m n s : ℕ}
    (D : TwinPhaseCompletionData F l r q q)
    (A : Fin m → Fin m → F.K) (C : Fin n → Fin n → F.K)
    (row column : Fin q ≃ Fin m × Fin n)
    (sector : Fin m) (number : Fin s ≃ {j // D.rightFactorLabel column j = sector})
    (t discardedPeriod : ℕ) (discardedPositive : 0 < discardedPeriod)
    (outerRoots : ∀ i j, A i j ^ discardedPeriod = 1)

local notation "Child" => D.rightFactorSectionData A C row column sector number (2 ^ t)
  discardedPeriod discardedPositive outerRoots

end SymPlGH.TwoSorted.TwinPhaseCompletionData
