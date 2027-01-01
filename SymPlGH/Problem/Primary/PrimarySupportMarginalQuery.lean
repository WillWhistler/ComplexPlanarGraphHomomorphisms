module

public import SymPlGH.Problem.Primary.PrimaryNormalizedSupportWord
public import SymPlGH.Problem.Actual.ActualBinaryFamilyPayment
public import SymPlGH.Problem.TypedPoweredPathFiniteQuery
public import SymPlGH.Problem.Native.NativePhaseCycleUniform
public import SymPlGH.Problem.Native.NativeMarkedFourCycleGram
public import SymPlGH.Problem.WeightedHadamardKernel
public import SymPlGH.Problem.Public.PublicFiniteQueryHardnessTransfer

/-!
# Actual flat pairing tests for the paid support marginals

The two physical tag fibres place the support counts at an active
degree. Their normalized source words are legal at the original
multiplied degrees. Nonhardness and the applicable pure-core pump
exclusion force flatness on the actual two-bundle read.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement
open scoped Classical BigOperators Matrix

variable {F : ExactFieldPresentation} {l r q m n : ℕ}
  (D : TwinPhaseCompletionData F l r q q)
  (C : Fin n → Fin n → F.K) (row column : Fin q ≃ Fin m × Fin n)
  (copies coupon : ℕ) (L R : PrimarySupportTag F.K q)

local notation "S" => D.primarySupportTagData C row column copies coupon L R

end SymPlGH.TwoSorted.TwinPhaseCompletionData
