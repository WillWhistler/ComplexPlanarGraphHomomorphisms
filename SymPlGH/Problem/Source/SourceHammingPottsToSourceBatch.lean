/-
Adapted from `planar-homomorphisms-lean/PlanarHom/HammingPottsToSource.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import SymPlGH.Problem.Source.SourceHammingPottsRecoveryBatch
public import SymPlGH.Problem.Source.SourceHammingPottsJointBatch
public import SymPlGH.Problem.Source.SourceHammingPottsIsolationBatch

/-! A complete costed Potts-to-original-language finite-query reduction. -/

@[expose] public section

noncomputable section
namespace PlanarHom.HammingPottsToSource
open Complexity Complexity.MixedCode FiniteLanguageAliases
open HammingPottsProductIdentities HammingPottsFieldFamily CartesianGeometry
open SymPlGH.Reduction.Exact
variable {K : IntermediateField ℚ ℝ} [FiniteDimensional ℚ K]
variable {q d bt ut dimension : ℕ}

/-- Recover a planar Potts value from the original matrix language by
selected-tensor recovery, label embedding and polynomial isolation. -/
def structuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin bt → Matrix (Fin q) (Fin q) K)
    (U : Fin ut → Fin q → K) (old : Fin bt)
    (hA : (SpectralFieldPresentation.realMatrix (M old)).PosDef)
    (hG : (DistanceKernelAvailability.graph (M old)).Connected)
    (hedge : ∀ i j, (DistanceKernelAvailability.graph (M old)).Adj i j →
      0 < EntropyCompletion.matrixLog (SpectralFieldPresentation.realMatrix (M old)) i j)
    (sizes : Fin d → ℕ) (hsizes : ∀ r, 2 ≤ sizes r)
    (e : DistanceKernelAvailability.graph (M old) ≃g
      hammingGraph (fun r => Fin (sizes r)))
    (s : ℕ) (hs : 2 ≤ s) (hoccurs : ∃ r, sizes r = s) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid 1 0))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid bt ut))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid 1 0} =>
        totalEvaluation
          (fun _ : Fin 1 => (FullLogarithmicProductIdentities.pottsMatrix :
            Matrix (Fin s) (Fin s) K))
          (fun u : Fin 0 => u.elim0) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // g.PlanarValid bt ut} =>
        totalEvaluation M U (fun _ => 1) g.val) := by
  let recovery := HammingPottsRecoveryReduction.structuredFiniteQuery basis sizes
    (fun r => lt_of_lt_of_le (by decide : 0 < 2) (hsizes r))
    s hoccurs e.toEquiv
  let joint := toJointTargetStructuredFiniteQuery basis M U
    (targetK sizes s e.toEquiv)
  let isolation := HammingPottsIsolationReduction.isolationStructuredFiniteQuery
    basis M U old hA hG hedge sizes hsizes e s hs
  exact isolation.comp (joint.comp recovery)

end PlanarHom.HammingPottsToSource
