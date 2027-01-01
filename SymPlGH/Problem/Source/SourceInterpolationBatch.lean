module

public import SymPlGH.Reduction.SourceCertifiedBatchFiniteQuery
public import PlanarHom.MatrixFamilyInterpolationMachines

/-!
# Certified source matrix-family interpolation

The source preparation machine computes both a finite query list and its
recovery metadata. Positive query indices allow a planar transformation
theorem to certify every generated query. The local finite-query compiler
preserves the metadata and recodes both binary list formats physically.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MatrixFamilyInterpolationMachines

open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.GraphInterpolationQueries
open PlanarHom.ProductInterpolationPreparationMachines
open SymPlGH.Reduction.Exact

variable {K : Type} [Field K] [Algebra ℚ K] [DecidableEq K]
variable {t dimension : ℕ}

/-- A source matrix-family interpolation with a certified query predicate
becomes a costed typed finite-query reduction. The batch size and recovery
metadata are computed by the source program. -/
def certifiedInterpolationFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (A B : Fin t → K) (selected : ℕ)
    (transform : ℕ → MixedCode → MixedCode)
    (htransform : FP inputEncoding encoding
      (fun pair : ℕ × MixedCode => transform pair.1 pair.2))
    (sourceGood targetGood : MixedCode → Prop)
    (source target : MixedCode → K)
    (hquery : ∀ g, sourceGood g → ∀ n, 1 ≤ n →
      targetGood (transform n g))
    (hcorrect : ∀ g, sourceGood g →
      recoverContext A
        ((preparation A B selected transform g).1,
          (preparation A B selected transform g).2.map target) =
        source g) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding sourceGood)
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding targetGood)
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // sourceGood g} => source g.val)
      (fun g : {g : MixedCode // targetGood g} => target g.val) := by
  apply sourceCertifiedPipelineFiniteQuery
    encoding encoding (metadataEncoding basis A)
    (numberFieldEncoding basis) (numberFieldEncoding basis)
    sourceGood targetGood source target
    (preparation A B selected transform) (recoverContext A)
    (fp_preparation basis A B selected transform htransform)
    (fp_recover_context basis A)
  · intro g hg query hmem
    obtain ⟨n, hn, _, rfl⟩ := query_mem hmem
    exact hquery g hg n hn
  · exact hcorrect

end PlanarHom.MatrixFamilyInterpolationMachines
