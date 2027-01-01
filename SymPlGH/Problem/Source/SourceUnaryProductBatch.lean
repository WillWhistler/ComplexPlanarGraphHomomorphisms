module

public import SymPlGH.Reduction.SourceCertifiedBatchFiniteQuery
public import PlanarHom.ProductInterpolationReductions

/-!
# Certified unary product interpolation

The source computes a finite sequence of parallel-unary planar queries
and interpolates the value with one selected unary table replaced. The
original binary tables, other unary tables and vertex background remain
present throughout the compiled reduction.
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

/-- Replace one unary table under the source's zero and equal-product
conditions, using its computed interpolation batch and exact field
recovery program. -/
def unaryProductStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix (Fin q) (Fin q) K)
    (U U' : Fin u → Fin q → K) (w : Fin q → K)
    (selected : Fin u)
    (hunchanged : ∀ label, label.val ≠ selected.val →
      U' label = U label)
    (hzero : ∀ i, U selected i = 0 → U' selected i = 0)
    (hproducts : HasProductMaps (U selected) (U' selected)) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid b u))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid b u))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid b u} =>
        totalEvaluation M U' w g.val)
      (fun g : {g : MixedCode // g.PlanarValid b u} =>
        totalEvaluation M U w g.val) := by
  apply sourceCertifiedPipelineFiniteQuery
    encoding encoding (metadataEncoding basis (U selected))
    (numberFieldEncoding basis) (numberFieldEncoding basis)
    (PlanarValid b u) (PlanarValid b u)
    (totalEvaluation M U' w) (totalEvaluation M U w)
    (unaryPreparation (U selected) (U' selected) selected.val)
    (recoverContext (U selected))
    (fp_unaryPreparation basis (U selected) (U' selected) selected.val)
    (fp_recover_context basis (U selected))
  · intro g hg query hquery
    obtain ⟨copies, _, _, rfl⟩ := mem_queries hquery
    exact hg.parallelUnaryLabel selected.val copies
  · intro g hg
    rw [totalEvaluation_valid M U' w g hg.1]
    exact unary_preparation_recovery_correct g hg.1 selected
      M U U' w hunchanged hzero
      (compatible_of_hasProductMaps _ _ hproducts)

end PlanarHom.Complexity.MixedCode
