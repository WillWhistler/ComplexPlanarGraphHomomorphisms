module

public import SymPlGH.Problem.HammingPottsPublicHardness
public import SymPlGH.Problem.TwoSorted.TwoSortedTypedRealPublicFiniteQuery
public import SymPlGH.Problem.Source.SourceCostedTypedSideAccess
public import SymPlGH.Problem.Source.SourceCostedXGadgetClosure
public import SymPlGH.Problem.Source.SourceCostedTypedRightAccess
public import SymPlGH.Problem.CostedCommonCube
public import SymPlGH.Problem.Source.SourceCostedXSpectralClosure
public import SymPlGH.Problem.Source.SourceCostedYSpectralBlocks
public import SymPlGH.Problem.Source.SourceTypedCfcBatch
public import SymPlGH.Problem.Source.SourceTypedAppendRealizationBatch
public import SymPlGH.Problem.Source.SourceDomainColorValue
public import SymPlGH.Reduction.StructuredFiniteQueryChangeSemantics
public import PlanarHom.TypedContextualSpectralRational
public import SymPlGH.Problem.Source.SourceTypedEffectiveOverfieldBatch
public import PlanarHom.TypedContextualSpectralEffective
public import SymPlGH.Problem.Source.SourceCostedYParallel
public import PlanarHom.TypedContextualSpectralClosure
public import SymPlGH.Problem.Source.SourceTypedGadgetAppendBatch
public import PlanarHom.TypedMixedPhysicalAvailabilityGram
public import PlanarHom.TypedContextualGadgetFieldMap
public import PlanarHom.TypedSideCommonChartSeed
public import SymPlGH.Problem.RealLanguagePublicSource
public import SymPlGH.Problem.RealFieldPresentation
public import SymPlGH.Problem.Public.PublicMixedFiniteQuery
public import SymPlGH.Problem.Public.PublicFiniteQueryHardnessTransfer
public import SymPlGH.Problem.Source.SourceGaugeMomentBatch
public import PlanarHom.RealLanguageCore
public import SymPlGH.Problem.Positive.PositiveNormalizedAmplitudeChart
public import PlanarHom.ActualTwinRemoval
public import PlanarHom.PositiveSourceFormsConditional
public import SymPlGH.Problem.Planar.PlanarHomFPFinal
public import PlanarHom.MixedEvaluationFieldMap
public import PlanarHom.FixedFieldEncodingTransport
public import PlanarHom.MainDichotomyFinalAssembly
public import PlanarHom.PositiveIsingFoundationClosed
public import SymPlGH.Problem.CostedBiasedTensorHardness
public import SymPlGH.Problem.Source.SourceOrdinaryCostedFamily
public import PlanarHom.OrdinaryFamilyGramSeed
public import PlanarHom.AvailableConnectedBooleanTensor
public import PlanarHom.AvailablePositiveUnitCore
public import PlanarHom.BooleanTensorEasyAssembly
public import PlanarHom.UnitBackgroundLanguage
public import PlanarHom.PositiveDefiniteDichotomyAssembly
public import PlanarHom.BooleanPDNormalization
public import PlanarHom.StrictTensorSupportBlocks
public import SymPlGH.Problem.Source.SourceCostedTypedContextualAvailability
public import PlanarHom.TypedMixedPhysicalAvailabilityValues
public import PlanarHom.RectangularCommonChartRigidity
public import PlanarHom.RectangularUnweightedSourceFormsConditional
public import PlanarHom.TractableBlockFormsConditional
public import SymPlGH.Problem.RankOneTensorRelabel
public import SymPlGH.Problem.SupportPublicPresentation
public import SymPlGH.Problem.SupportBlockAlgorithm
public import SymPlGH.Problem.Planar.PlanarHomReverseFP
/-!
# Support-component assembly with positive cross blocks

A support component may have a displayed positive bipartite cross
block in any fixed colour order. Its exact field, row and column
conditions are carried by a certificate. The public restriction and
component assembly machines retain the original answer encoding.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open Classical
open SymPlGH.TwoSorted
open PlanarHom.RootedRestriction
open PlanarHom.AlgebraicProductInterpolation
open PlanarHom.AlgebraicProductInterpolation.RealLanguage

/-- A fixed-field positive bipartite cross block, with distinct
projective rows and columns, presented in an arbitrary colour order. -/
structure PositiveCrossBlockCertificate {q : ℕ}
    (Q : Presentation q) where
  x : ℕ
  y : ℕ
  d : ℕ
  x_pos : 0 < x
  y_pos : 0 < y
  source : IntermediateField ℚ ℝ
  basis : Module.Basis (Fin d) ℚ source
  block : Matrix (Fin x) (Fin y) source
  embedding : source →ₐ[ℚ] Q.field.K
  colours : Fin q ≃ Fin (x + y)
  table : ∀ i j,
    embedding (PlanarHom.TypedBipartiteContext.crossFin block
      (colours i) (colours j)) = Q.interaction.table i j
  positive : ∀ i j, 0 < (block i j : ℝ)
  rows : ∀ i j, i ≠ j → ∀ t : ℝ,
    (fun k => (block i k : ℝ)) ≠
      t • (fun k => (block j k : ℝ))
  columns : ∀ i j, i ≠ j → ∀ t : ℝ,
    (fun k => (block k i : ℝ)) ≠
      t • (fun k => (block k j : ℝ))

end SymPlGH.GHStatement
