module

public import SymPlGH.Reduction.SourceCertifiedBatchFiniteQuery
public import PlanarHom.BooleanRetainedRootReduction

/-!
# Costed positive-root recovery from a retained Boolean tensor

The source program counts components, queries the retained tensor once,
and extracts the nonnegative root of its partition value. The query is
the original planar graph with the retained matrix in its sole binary
slot, so the finite-query reduction has the same input and output field.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.BooleanRetainedRootReduction

open Complexity Complexity.MixedCode
open SymPlGH.Reduction.Exact

variable {K : IntermediateField ℚ ℝ} [FiniteDimensional ℚ K]
variable {dimension d q : ℕ}

/-- The supplied nonempty coordinate set and positivity of the Boolean
factor make the positive-root recovery exact on planar inputs. -/
def structuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (e : Fin q ≃ (Fin d → Bool)) (S : Finset (Fin d)) (hS : S.Nonempty)
    (B : Matrix Bool Bool K) (hB : ∀ i j, 0 ≤ (B i j : ℝ)) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 0))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 0))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid 1 0} =>
        totalEvaluation (fun _ : Fin 1 => B) (fun u : Fin 0 => u.elim0)
          (fun _ => 1) g.val)
      (fun g : {g : MixedCode // g.PlanarValid 1 0} =>
        totalEvaluation (fun _ : Fin 1 => matrix e S B)
          (fun u : Fin 0 => u.elim0) (fun _ => 1) g.val) := by
  apply sourceCertifiedPipelineFiniteQuery encoding encoding BitEncoding.unaryNat
    (numberFieldEncoding basis) (numberFieldEncoding basis)
    (PlanarValid 1 0) (PlanarValid 1 0)
    (totalEvaluation (fun _ : Fin 1 => B) (fun u : Fin 0 => u.elim0) (fun _ => 1))
    (totalEvaluation (fun _ : Fin 1 => matrix e S B)
      (fun u : Fin 0 => u.elim0) (fun _ => 1))
    prepare (recover basis S) fp_prepare (fp_recover basis S)
  · intro g hg z hz
    obtain rfl := List.mem_singleton.mp hz
    exact hg
  · intro g hg
    simp only [prepare, List.map_cons, List.map_nil,
      totalEvaluation_valid _ _ _ _ hg.1]
    rw [evaluate_homogeneous, evaluate_homogeneous,
      ← GraphComponentCode.componentCount_eq_parts_length g hg.1]
    exact recover_partition basis (g.toMultiGraph hg.1) e S hS B hB

end PlanarHom.BooleanRetainedRootReduction
