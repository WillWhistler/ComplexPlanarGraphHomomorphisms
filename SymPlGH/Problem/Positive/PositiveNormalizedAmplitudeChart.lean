module

public import SymPlGH.Problem.RealFieldPresentation
public import SymPlGH.Problem.RealLanguagePublicFiniteQuery
public import SymPlGH.Problem.Public.PublicMixedFiniteQuery
public import SymPlGH.Problem.Public.PublicFiniteQueryHardnessTransfer
public import SymPlGH.Problem.Source.SourcePositiveUnaryPowerBatch
public import SymPlGH.Problem.Source.SourceDiagonalUnaryBatch
public import SymPlGH.Problem.Source.SourceGaugeMomentBatch
public import PlanarHom.PositiveNormalizationSourcePrograms
public import PlanarHom.SpectralRealAvailability
public import SymPlGH.Problem.CostedBiasedTensorHardness
public import SymPlGH.Problem.Source.SourceOrdinaryCostedFamily
public import PlanarHom.OrdinaryFamilyGramSeed
public import PlanarHom.AvailableConnectedBooleanTensor
public import PlanarHom.AvailablePositiveUnitCore
public import SymPlGH.Problem.Planar.PlanarHomFPFinal
public import PlanarHom.RealLanguageCore
public import PlanarHom.MixedEvaluationFieldMap
public import PlanarHom.FixedFieldEncodingTransport
public import PlanarHom.MainDichotomyFinalAssembly
public import PlanarHom.PositiveIsingFoundationClosed
public import PlanarHom.BooleanTensorEasyAssembly
public import PlanarHom.UnitBackgroundLanguage
public import SymPlGH.Problem.Source.SourceActualTwinBatch
public import SymPlGH.Problem.Source.SourceConnectedRestrictionBatch
public import SymPlGH.Problem.Source.SourceInterpolationBatch
public import PlanarHom.WeightedSpectralAppendReduction
public import SymPlGH.Problem.Source.SourceFieldBatch
public import PlanarHom.InverseDiagonalAvailability
public import SymPlGH.Reduction.SourceCertifiedBatchFiniteQuery
public import PlanarHom.WeightedGramAvailability
public import PlanarHom.FisherExpansionMachines
public import SymPlGH.Problem.Source.SourceLabelAliasBatch
public import PlanarHom.LoopCancellationReduction
public import PlanarHom.PrescribedDomainAliases
public import PlanarHom.PositiveWeightRemovalReduction
public import PlanarHom.ActualTwinRemoval
public import PlanarHom.Normalization
public import SymPlGH.Problem.RealLanguagePublicSource
public import PlanarHom.ZeroOneGramBlockClassification
public import SymPlGH.Problem.Positive.PositiveSupportPublicTensor
public import PlanarHom.MainStructuralSupportTransport
public import PlanarHom.PositiveClassMomentRigidity
public import SymPlGH.Problem.Source.SourceAppendedProductBatch
public import SymPlGH.Problem.Source.SourceRealPresentationBatch
public import PlanarHom.PositiveClassMomentWeightBridge
public import PlanarHom.PositiveClassMomentAvailability
public import PlanarHom.FiniteMomentFiberEquivalence

@[expose] public section

/-
The fiber-to-product assembly follows
`planar-homomorphisms-lean/PlanarHom/CommonAmplitudeCoordinates.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

/-!
# A common amplitude coordinate for positive normalized row classes

Pairwise amplitude-preserving row-fiber bijections assemble into one
product chart. The first coordinate is the literal numbered actual-row
class; the second coordinate carries a common positive diagonal value.
-/

noncomputable section

namespace SymPlGH.GHStatement

open PlanarHom
open PlanarHom.ActualTwins
open PlanarHom.PositiveNormalizationSourcePrograms
open PlanarHom.SpectralFieldPresentation
open PlanarHom.AlgebraicProductInterpolation
open PlanarHom.AlgebraicProductInterpolation.RealLanguage

end SymPlGH.GHStatement
