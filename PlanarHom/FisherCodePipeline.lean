/-
Adapted from `planar-homomorphisms-lean/PlanarHom/FisherCodePipeline.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.FisherPipelineValidity
public import PlanarHom.FisherCubicWeightSemantics
public import PlanarHom.FisherReferenceMachines

/-! exact numeric Ising/Fisher pipeline. The original weighted polynomial
identity is transported through the actual serialized occurrence bijections. -/

@[expose] public section

noncomputable section
open Classical
namespace PlanarHom.FisherCodePipeline
open Complexity MultiGraph FisherCodeMachines
variable {K : Type} [Field K] [Algebra ℚ K]

 theorem matching_identity (φ : K→+*ℝ) {g : MixedCode} {bt ut : ℕ}
    (hg : g.Valid bt ut) (x : List K) :
    ((code g).toMultiGraph (valid hg)).perfectMatchingSum
      (fun e=>φ ((FisherCubicCode.weights (intermediate g)
        (FisherExpansionCode.weights g (FisherContourOrder.computedRows g) x)).getD e.val 0))=
      (4:ℝ)^g.vertices*(g.toMultiGraph hg).evenSubgraphSum (fun e=>φ (x.getD e.val 0)) := by
  exact (FisherCubicCode.matchingSum_weights (intermediate g) (intermediate_valid hg) (intermediate_cubic hg) φ
    (FisherExpansionCode.weights g (FisherContourOrder.computedRows g) x)).trans
      (FisherExpansionCode.evenSubgraphSum_weights g hg (FisherContourOrder.ordering g hg)
        (FisherContourOrder.computed_realizes g hg) φ x)

 theorem isingWeights_get (ρ : K) (g : MixedCode) (e : Fin g.edges.length) :
    (isingWeights ρ g).getD e.val 0=(1-ρ)/(1+ρ) := by
  simp [isingWeights,List.getD_eq_getElem?_getD,e.isLt]

end PlanarHom.FisherCodePipeline

/-! Alias for the raw edge-item codec used by the Ising identity. -/
namespace PlanarHom.PlanarityOrientedForest
abbrev edgeCode := FisherCodeMachines.edgeCode
end PlanarHom.PlanarityOrientedForest
