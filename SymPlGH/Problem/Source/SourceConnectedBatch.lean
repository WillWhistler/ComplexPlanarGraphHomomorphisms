module

public import SymPlGH.Reduction.SourceCertifiedBatchFiniteQuery
public import PlanarHom.GraphComponentReduction

/-!
# The source connected-component reduction as a typed finite query

The actual PlanarHom component machine prints every connected planar
component, including isolated vertices. The source field-product machine
recovers the original partition function. The query-list proof is attached
to each component without changing its binary code.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.GraphComponentCode

open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Reduction.Exact

variable {C K : Type} [Fintype C] [Field K] [Algebra ℚ K]
variable {dimension b u : ℕ}

/-- The connected-component step used by the source structural theorem,
with actual costed query and recovery programs and certified planar queries. -/
def componentStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix C C K) (U : Fin u → C → K)
    (w : C → K) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict
        MixedCode.encoding.toFinEncoding (MixedCode.PlanarValid b u))
      (SymPlGH.BitEncoding.restrict
        MixedCode.encoding.toFinEncoding
        (fun g => g.PlanarValid b u ∧
          (support g).Connected ∧ 0 < g.vertices))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid b u} =>
        totalEvaluation M U w g.val)
      (fun g : {g : MixedCode // g.PlanarValid b u ∧
          (support g).Connected ∧ 0 < g.vertices} =>
        totalEvaluation M U w g.val) := by
  apply sourceCertifiedBatchFiniteQuery
    MixedCode.encoding MixedCode.encoding
    (numberFieldEncoding basis) (numberFieldEncoding basis)
    (MixedCode.PlanarValid b u)
    (fun g => g.PlanarValid b u ∧
      (support g).Connected ∧ 0 < g.vertices)
    (totalEvaluation M U w) (totalEvaluation M U w)
    components (fun _ answers => answers.prod)
  · exact GraphComponentMachines.fp_components
  · exact (fp_snd MixedCode.encoding
      (numberFieldEncoding basis).list).comp
      (PlanarHom.MaterializedFieldListMachines.fp_product basis)
  · exact components_promises
  · intro g hg
    rw [totalEvaluation_valid M U w g hg.1]
    exact (evaluate_components g hg.1 M U w).symm

end PlanarHom.GraphComponentCode
