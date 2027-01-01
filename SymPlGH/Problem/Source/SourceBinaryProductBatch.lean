module

public import SymPlGH.Reduction.SourceCertifiedBatchFiniteQuery
public import PlanarHom.ProductInterpolationReductions

/-!
# Certified binary product interpolation

The source computes parallel-edge planar queries for one selected binary
table and recovers the transformed partition value by a fixed-field
interpolation program. Every generated query retains the original labels,
unaries and background vertex weights.
-/

@[expose] public section

noncomputable section
namespace PlanarHom.Complexity.MixedCode
open PlanarHom.Complexity
open PlanarHom.ProductCompatibility
open PlanarHom.ProductInterpolationPreparationMachines
open PlanarHom.PreparedRecoveryCorrectness
open PlanarHom.GraphInterpolationQueries
open SymPlGH.Reduction.Exact
variable {K : Type} [Field K] [Algebra ℚ K] [DecidableEq K]
variable {q dimension b u : ℕ}

/-- Replace one binary table under the source's zero and equal-product
conditions, with planar queries and a costed exact recovery program. -/
def binaryProductStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M M' : Fin b → Matrix (Fin q) (Fin q) K)
    (U : Fin u → Fin q → K) (w : Fin q → K)
    (selected : Fin b)
    (hunchanged : ∀ label, label.val ≠ selected.val → M' label = M label)
    (hzero : ∀ i j, M selected i j = 0 → M' selected i j = 0)
    (hproducts : HasProductMaps
      (fun p : Fin q × Fin q => M selected p.1 p.2)
      (fun p : Fin q × Fin q => M' selected p.1 p.2)) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid b u))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid b u))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid b u} => totalEvaluation M' U w g.val)
      (fun g : {g : MixedCode // g.PlanarValid b u} => totalEvaluation M U w g.val) := by
  let A := binaryAlphabet (M selected)
  let B := binaryAlphabet (M' selected)
  apply sourceCertifiedPipelineFiniteQuery
    encoding encoding (metadataEncoding basis A)
    (numberFieldEncoding basis) (numberFieldEncoding basis)
    (PlanarValid b u) (PlanarValid b u)
    (totalEvaluation M' U w) (totalEvaluation M U w)
    (binaryPreparation A B selected.val) (recoverContext A)
    (fp_binaryPreparation basis A B selected.val) (fp_recover_context basis A)
  · intro g hg query hquery
    obtain ⟨copies, _, _, rfl⟩ := mem_queries hquery
    exact hg.parallelLabel selected.val copies
  · intro g hg
    rw [totalEvaluation_valid M' U w g hg.1]
    exact binary_preparation_recovery_correct g hg.1 selected
      M M' U w hunchanged hzero
      (compatible_of_hasProductMaps _ _ hproducts)
end PlanarHom.Complexity.MixedCode
