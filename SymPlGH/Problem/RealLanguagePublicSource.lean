module

public import SymPlGH.Problem.RealLanguagePublicFiniteQuery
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
public import PlanarHom.ZeroOneGramSourceAvailability
public import SymPlGH.Problem.Public.PublicMixedFiniteQuery
public import SymPlGH.Problem.Public.PublicFiniteQueryHardnessTransfer
public import PlanarHom.SpectralRealAvailability

/-!
# Public access to a unit-weight generated real language

A public presentation of a generated real matrix can use a larger fixed
answer field. Its plane graph is first printed as a one-label mixed code;
the exact field embedding then returns an answer in the generated field.
The supplied source reduction subsequently reaches the target public GH
problem. Every stage is a costed finite query.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.AlgebraicProductInterpolation
open PlanarHom.AlgebraicProductInterpolation.RealLanguage
open SymPlGH.Reduction.Exact

/-- An exact public presentation of a unit-weight real language reduces
to any public problem reached by its generated-field mixed evaluation. -/
def realLanguagePublicSourceFiniteQuery
    {sourceColours targetColours : ℕ}
    (source : Presentation sourceColours)
    (target : Presentation targetColours)
    (L : RealLanguage sourceColours 1 0)
    (ψ : L.field →ₐ[ℚ] source.field.K)
    (hM : ∀ i j, ψ (L.matricesK 0 i j) = source.interaction.table i j)
    (hunit : ∀ i, L.weights i = 1)
    (access : StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 0))
      publicInputBits.toFinEncoding
      (numberFieldEncoding L.basis).toFinEncoding
      (numberFieldEncoding target.field.planarHomBasis).toFinEncoding
      (fun input : {g : MixedCode // g.PlanarValid 1 0} =>
        totalEvaluation L.matricesK L.unariesK L.weightsK input.val)
      (value target)) :
    StructuredFiniteQuery
      publicInputBits.toFinEncoding publicInputBits.toFinEncoding
      (numberFieldEncoding source.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding target.field.planarHomBasis).toFinEncoding
      (value source) (value target) := by
  have hm : (fun label i j => ψ (L.matricesK label i j)) =
      (fun _ : Fin 1 => source.interaction.table) := by
    funext label i j
    simpa only [Fin.eq_zero label] using hM i j
  have hu : (fun label i => ψ (L.unariesK label i)) =
      (fun u : Fin 0 => Fin.elim0 u) := by
    funext label
    exact label.elim0
  have hw : (fun i => ψ (L.weightsK i)) = (fun _ => 1) := by
    funext i
    have he : L.weightsK i = 1 :=
      congrFun (L.weightsK_eq_one hunit) i
    simp only [he, map_one]
  let field := fieldMapStructuredFiniteQuery L.basis
    source.field.planarHomBasis ψ L.matricesK L.unariesK L.weightsK
  have field' : StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 0))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 0))
      (numberFieldEncoding source.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding L.basis).toFinEncoding
      (fun input : {g : MixedCode // g.PlanarValid 1 0} =>
        totalEvaluation
          (fun _ : Fin 1 => source.interaction.table)
          (fun u : Fin 0 => Fin.elim0 u) (fun _ => 1) input.val)
      (fun input : {g : MixedCode // g.PlanarValid 1 0} =>
        totalEvaluation L.matricesK L.unariesK L.weightsK input.val) := by
    simpa only [hm, hu, hw] using field
  exact access.comp (field'.comp (publicToOneLabelMixedFiniteQuery source))

end SymPlGH.GHStatement
