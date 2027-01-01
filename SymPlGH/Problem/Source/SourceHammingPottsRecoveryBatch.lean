/-
Adapted from `planar-homomorphisms-lean/PlanarHom/HammingPottsRecoveryReduction.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import SymPlGH.Reduction.SourceCertifiedBatchFiniteQuery
public import PlanarHom.HammingPottsRecoveryReduction

/-! A certified Potts-to-selected-tensor query. The physical query writer
retains the planar graph and records its vertex count; the source's exact
root-recovery program reconstructs the Potts value. -/

@[expose] public section

noncomputable section
namespace PlanarHom.HammingPottsRecoveryReduction
open Complexity Complexity.MixedCode PairProjectionMachines MachineComposition
open HammingPottsProductIdentities HammingPottsFieldFamily HammingPottsTensorPartition
open SymPlGH.Reduction.Exact
variable {K : IntermediateField ℚ ℝ} [FiniteDimensional ℚ K]
variable {dimension d q : ℕ}

/-- Costed recovery of a Potts evaluation from the selected Hamming
tensor, including the graph-dependent exact root calculation. -/
def structuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (sizes : Fin d → ℕ) (hsizes : ∀ r, 0 < sizes r)
    (s : ℕ) (hoccurs : ∃ r, sizes r = s)
    (e : Fin q ≃ Color sizes) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 0))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 0))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid 1 0} =>
        totalEvaluation
          (fun _ : Fin 1 => (FullLogarithmicProductIdentities.pottsMatrix :
            Matrix (Fin s) (Fin s) K))
          (fun u : Fin 0 => u.elim0) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // g.PlanarValid 1 0} =>
        totalEvaluation
          (fun _ : Fin 1 => targetK sizes s e)
          (fun u : Fin 0 => u.elim0) (fun _ => 1) g.val) := by
  let H := fun _ : Fin 1 => targetK (K := K) sizes s e
  let A := fun _ : Fin 1 =>
    (FullLogarithmicProductIdentities.pottsMatrix : Matrix (Fin s) (Fin s) K)
  let UH : Fin 0 → Fin q → K := fun u => u.elim0
  let UA : Fin 0 → Fin s → K := fun u => u.elim0
  apply sourceCertifiedPipelineFiniteQuery encoding encoding BitEncoding.unaryNat
    (numberFieldEncoding basis) (numberFieldEncoding basis)
    (PlanarValid 1 0) (PlanarValid 1 0)
    (totalEvaluation A UA (fun _ => 1))
    (totalEvaluation H UH (fun _ => 1))
    prepare (HammingPottsRootRecovery.recover basis sizes s)
    fp_prepare (HammingPottsRootRecovery.fp_recover basis sizes s)
  · intro g hg query hquery
    have he : query = g := by
      simpa only [prepare, List.mem_singleton] using hquery
    subst query
    exact hg
  · intro g hg
    simp only [prepare, List.map_singleton]
    rw [totalEvaluation_valid A UA (fun _ => 1) g hg.1]
    rw [totalEvaluation_valid H UH (fun _ => 1) g hg.1]
    change HammingPottsRootRecovery.recover basis sizes s
      (g.vertices, [g.evaluate hg.1 H UH (fun _ => 1)]) =
      g.evaluate hg.1 A UA (fun _ => 1)
    rw [evaluate_homogeneous, evaluate_homogeneous]
    simpa only [Fintype.card_fin] using
      HammingPottsRootRecovery.recover_partition basis
        (g.toMultiGraph hg.1) sizes hsizes s hoccurs e

end PlanarHom.HammingPottsRecoveryReduction
