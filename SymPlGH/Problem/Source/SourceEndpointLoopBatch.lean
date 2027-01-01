module

public import SymPlGH.Reduction.SourceCertifiedBatchFiniteQuery
public import PlanarHom.EndpointLoopAvailability

/-!
# Costed endpoint-loop decoration

The source writer replaces each use of an appended decorated matrix by
the old matrix and a fixed number of loops at both endpoints. Its
planarity and evaluation proofs cover input loops and companion labels.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.EndpointLoopMachines

open Complexity Complexity.MixedCode FiniteLanguageAliases PairProjectionMachines
open SymPlGH.Reduction.Exact

variable {C K : Type} [Fintype C] [Field K] [Algebra ℚ K]
variable {b u dimension : ℕ}

/-- A fixed endpoint-loop decorated label is physically available from
the original finite binary palette through one planar query. -/
def endpointLoopStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix C C K) (U : Fin u → C → K)
    (w : C → K) (old : Fin b) (k : ℕ) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid (b+1) u))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid b u))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid (b+1) u} =>
        totalEvaluation (appendOne M (decorated (M old) k)) U w g.val)
      (fun g : {g : MixedCode // g.PlanarValid b u} =>
        totalEvaluation M U w g.val) := by
  apply sourceCertifiedBatchFiniteQuery encoding encoding
    (numberFieldEncoding basis) (numberFieldEncoding basis)
    (PlanarValid (b+1) u) (PlanarValid b u)
    (totalEvaluation (appendOne M (decorated (M old) k)) U w)
    (totalEvaluation M U w)
    (fun g => [transform old k g]) (fun _ answers => answers.sum)
  · exact ((fp_transform old k).pair
      (fp_const encoding encoding.list [])).comp
        (ListMutationMachines.fp_cons encoding)
  · exact (fp_snd encoding (numberFieldEncoding basis).list).comp
      (MaterializedFieldListMachines.fp_sum basis)
  · intro g hg query hquery
    obtain rfl := List.mem_singleton.mp hquery
    exact transform_planar old k g hg
  · intro g hg
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [totalEvaluation_valid _ _ _ _ (transform_planar old k g hg).1]
    rw [totalEvaluation_valid _ _ _ _ hg.1]
    exact evaluate_transform old k g hg.1 M U w
      (transform_planar old k g hg).1

end PlanarHom.EndpointLoopMachines
