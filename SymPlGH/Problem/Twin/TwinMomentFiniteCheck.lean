module

public import SymPlGH.Problem.Twin.TwinContraction
public import SymPlGH.Problem.Degree.DegreeWeightedMomentProgram
public import SymPlGH.Problem.Twin.TwinQuotient
public import SymPlGH.Problem.Positive.PositiveCrossSourceCertificate
public import SymPlGH.Problem.TwoSorted.TwoSortedSideGaugeClasses
public import SymPlGH.Problem.SupportPublicPresentation
public import SymPlGH.Problem.Positive.PositiveCrossSupportComponents
public import SymPlGH.Problem.Planar.PlanarHomFPFinal
public import PlanarHom.RealLanguageCore
public import PlanarHom.MixedEvaluationFieldMap
public import PlanarHom.FixedFieldEncodingTransport
public import PlanarHom.MainDichotomyFinalAssembly
public import PlanarHom.RootedColorRestriction
public import SymPlGH.Problem.RealLanguagePublicSource
public import SymPlGH.Problem.Source.SourceBinaryProductBatch
public import PlanarHom.Corollary32Field
public import SymPlGH.Reduction.SourceCertifiedBatchFiniteQuery
public import PlanarHom.MixedLabelExpansionReductions
public import PlanarHom.ParallelSquareReduction
public import SymPlGH.Problem.Source.SourceRealPresentationBatch
public import PlanarHom.NonbasicSupportHardness
public import SymPlGH.Problem.Source.SourceActualTwinBatch
public import SymPlGH.Problem.Source.SourceConnectedRestrictionBatch
public import SymPlGH.Problem.Source.SourceInterpolationBatch
public import PlanarHom.WeightedSpectralAppendReduction
public import SymPlGH.Problem.Source.SourceFieldBatch
public import PlanarHom.InverseDiagonalAvailability
public import PlanarHom.WeightedGramAvailability
public import PlanarHom.FisherExpansionMachines
public import SymPlGH.Problem.Source.SourceLabelAliasBatch
public import PlanarHom.LoopCancellationReduction
public import PlanarHom.PrescribedDomainAliases
public import PlanarHom.PositiveWeightRemovalReduction
public import PlanarHom.ActualTwinRemoval
public import PlanarHom.ActualTwinRealAvailability
public import PlanarHom.UnitBackgroundLanguage
public import PlanarHom.ZeroOneGramBlockClassification
public import SymPlGH.Problem.Positive.PositiveSupportPublicTensor
public import PlanarHom.ZeroOneGramMatching
public import SymPlGH.Problem.ZeroOneBasicBlock
public import PlanarHom.ZeroOneReducedMatchingLift
public import PlanarHom.ZeroOneDifunctionalComponents
public import PlanarHom.NonnegativeSupportShapesBasic
public import SymPlGH.Problem.CostedBiasedTensorHardness
public import SymPlGH.Problem.Source.SourceOrdinaryCostedFamily
public import PlanarHom.OrdinaryFamilyGramSeed
public import PlanarHom.AvailableConnectedBooleanTensor
public import PlanarHom.AvailablePositiveUnitCore
public import PlanarHom.PositiveIsingFoundationClosed
public import PlanarHom.BooleanTensorEasyAssembly
public import SymPlGH.Problem.Twin.TwinQuotientCommonMomentField
public import SymPlGH.Problem.Twin.TwinExpansion
public import PlanarHom.Moments

/-!
# Finite checks for equality of GH class moments

The moment of a class is a finite sum of powers of fixed amplitudes.
Grouping equal amplitudes gives one coefficient per distinct base.
Vandermonde uniqueness then reduces equality at every degree to the
first `n` degrees, where `n` is the number of distinct amplitudes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open scoped BigOperators

variable {K : Type} [Field K]

/-- The first `n` samples determine the coefficients at `n` distinct
bases. -/
theorem finitePowerMoment_coefficients_eq_of_initial
    {I : Type} [Fintype I]
    (base left right : I → K) (hbase : Function.Injective base)
    (h : ∀ t : Fin (Fintype.card I),
      (∑ i, left i * base i ^ (t : ℕ)) =
        ∑ i, right i * base i ^ (t : ℕ)) :
    left = right := by
  classical
  let equiv : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  have hleft (t : Fin (Fintype.card I)) :
      (∑ j : Fin (Fintype.card I),
        left (equiv.symm j) * base (equiv.symm j) ^ (t : ℕ)) =
      ∑ i : I, left i * base i ^ (t : ℕ) := by
    apply Fintype.sum_equiv equiv.symm
    intro j
    rfl
  have hright (t : Fin (Fintype.card I)) :
      (∑ j : Fin (Fintype.card I),
        right (equiv.symm j) * base (equiv.symm j) ^ (t : ℕ)) =
      ∑ i : I, right i * base i ^ (t : ℕ) := by
    apply Fintype.sum_equiv equiv.symm
    intro j
    rfl
  have heq : (fun j : Fin (Fintype.card I) => left (equiv.symm j)) =
      fun j => right (equiv.symm j) := by
    apply PlanarHom.finite_moment_unique
      (δ := fun j => base (equiv.symm j))
    · exact hbase.comp equiv.symm.injective
    · intro t
      exact (hleft t).trans ((h t).trans (hright t).symm)
  funext i
  have hi := congrFun heq (equiv i)
  simpa using hi

end SymPlGH.GHStatement
