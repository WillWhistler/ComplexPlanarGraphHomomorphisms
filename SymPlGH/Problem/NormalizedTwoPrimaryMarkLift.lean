module

public import SymPlGH.Problem.Primary.PrimaryInnerMomentRead
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Ring.Parity
public import SymPlGH.Problem.CharacterFourCycleAutocorrelation
public import SymPlGH.Problem.Native.NativeMarkedFourCycleGram
public import SymPlGH.Problem.Native.NativeNeutralReturnNumbering
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedBoundaryRays
public import SymPlGH.Problem.Binary.BinaryFrameCoefficientEmbedding
public import SymPlGH.Core.OrdinaryReducedGramCoefficientRead
public import SymPlGH.Problem.Odd.OddDerivativeCubeSignedWords
public import SymPlGH.Problem.Odd.OddSectionFiniteFourCycle
public import SymPlGH.Problem.TwoPrimary.TwoPrimaryProjectionPower
public import SymPlGH.Problem.Ordered.OrderedMomentSplitWeights
public import SymPlGH.Problem.CycleKernelAlgebra
public import SymPlGH.Problem.ProductBoundaryFrame
public import SymPlGH.Problem.Native.NativeMomentTorsion
public import SymPlGH.Problem.Native.NativeOrientedUnaryTorsion
public import SymPlGH.Problem.NormalizedMomentRootResources
public import SymPlGH.Problem.NormalizedMomentBoundary
public import SymPlGH.Problem.Native.NativeSchurPumpOddQuotient
public import SymPlGH.Problem.Public.PublicFiniteQueryHardnessTransfer
public import SymPlGH.Problem.CrossGeneratorTranspose
public import SymPlGH.Problem.Primary.PrimaryFourierWordPayment
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import SymPlGH.Problem.Primary.PrimarySectionFieldPairing
public import SymPlGH.Problem.WeightedSupportHadamard
public import SymPlGH.Literature.LamLeungPrimePower
public import SymPlGH.Problem.WeightedCharacterSupport
public import SymPlGH.Problem.Flat.FlatProductSupportRead
public import SymPlGH.Problem.Primary.PrimarySupportMarginalQuery
public import SymPlGH.Statement.ComplexUnaryExtension
public import SymPlGH.Core.Finite.FiniteRationalPhaseNormalization
public import SymPlGH.Bridge.PresentationComplexEmbedding
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import SymPlGH.Problem.Primary.PrimaryOpenLiteralRows
public import SymPlGH.Problem.DephasedPrimaryTensor
public import SymPlGH.Problem.Actual.ActualTwinIndicators
public import SymPlGH.Problem.Primary.PrimaryFourierDescent
public import Mathlib.GroupTheory.OrderOfElement
public import SymPlGH.Problem.GridCoreInvertibility
public import SymPlGH.Problem.Finite.FiniteBareFrameNoPump
public import SymPlGH.Problem.Primary.PrimaryOpenTensorProduct
public import SymPlGH.Core.ProjectiveFrame
public import SymPlGH.Problem.RightSectionOddPhase
public import SymPlGH.Problem.TwoPrimary.TwoPrimaryOddMarkFactors

public import SymPlGH.Problem.TwoPrimary.TwoPrimaryDephasedMarkLift
public import SymPlGH.Problem.Primary.PrimaryPhaseFieldMap

/-!
# Extract the projected marks from actual normalized moments
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement (IsTuringHard)
open scoped Classical Matrix

variable {F : ExactFieldPresentation} {l r q m n : ℕ}
  (D : TwinPhaseCompletionData F l r q q)
  (A : Matrix (Fin m) (Fin m) F.K) (C : Matrix (Fin n) (Fin n) F.K)
  (row column : Fin q ≃ Fin m × Fin n)

local notation "P" => D.normalizedCompletedPresentation
local notation "R" => D.normalizedCompletedPalette

variable {G : Type} [CommGroup G] [Fintype G]

end SymPlGH.TwoSorted.TwinPhaseCompletionData
