module

public import SymPlGH.Problem.Native.NativeMarkedFourCycleGram
public import SymPlGH.Problem.Native.NativeNeutralReturnNumbering
public import SymPlGH.Problem.Native.NativeCodeUniformAtomRead
public import SymPlGH.Problem.Odd.OddDerivativeCubeSignedWords
public import SymPlGH.Problem.ChargedSectionPairingRatios
public import SymPlGH.Problem.Ordered.OrderedMomentSplitWeights
public import SymPlGH.Problem.CycleKernelAlgebra
public import SymPlGH.Problem.ProductBoundaryFrame
public import SymPlGH.Problem.Native.NativeMomentTorsion
public import SymPlGH.Problem.Native.NativeOrientedUnaryTorsion
public import SymPlGH.Problem.NormalizedMomentRootResources
public import SymPlGH.Problem.NormalizedMomentBoundary
public import SymPlGH.Problem.TwoSorted.TwoSortedTerminalRootProducts
public import SymPlGH.Problem.WeightedHadamardKernel
public import SymPlGH.Problem.Native.NativeSchurPumpOddQuotient
public import SymPlGH.Problem.Primary.PrimaryRightSectionData
public import SymPlGH.Problem.Primary.PrimaryFourierWordPayment
public import SymPlGH.Problem.Public.PublicFiniteQueryHardnessTransfer

/-!
# Original degree words in a paid primary section

The restricted shore retains its physical class moments. Its own
normalization changes only a common scalar, including for the
positive powers of a word. The pure section comes with the exact
original class-restriction query.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement
open scoped Classical BigOperators Matrix

variable {F : ExactFieldPresentation} {l r q m n s : ℕ}
  (D : TwinPhaseCompletionData F l r q q)
  (A : Fin m → Fin m → F.K) (C : Fin n → Fin n → F.K)
  (row column : Fin q ≃ Fin m × Fin n)
  (sector : Fin m) (number : Fin s ≃ {j // D.rightFactorLabel column j = sector})
  (retainedPeriod discardedPeriod : ℕ) (discardedPositive : 0 < discardedPeriod)
  (outerRoots : ∀ i j, A i j ^ discardedPeriod = 1)

local notation "S" => D.rightFactorSectionData A C row column sector number retainedPeriod discardedPeriod
  discardedPositive outerRoots

end SymPlGH.TwoSorted.TwinPhaseCompletionData
