/-
Adapted from `planar-homomorphisms-lean/PlanarHom/DistanceKernelAvailability.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import SymPlGH.Problem.Source.SourceSpectralParameterBatch
public import SymPlGH.Problem.Source.SourceUniformMatrixPowerBatch
public import SymPlGH.Problem.Source.SourceUniformSquaredKernelBatch
public import PlanarHom.DistanceKernelAvailability

/-! Costed uniform rational distance-kernel availability. -/

@[expose] public section

noncomputable section
namespace PlanarHom.DistanceKernelAvailability
set_option backward.isDefEq.respectTransparency false
open Complexity Complexity.MixedCode FiniteLanguageAliases EffectiveProductTransfer
open SymPlGH.Reduction.Exact
variable {K : IntermediateField ℚ ℝ} [FiniteDimensional ℚ K]
variable {q bt ut dimension : ℕ}

omit [FiniteDimensional ℚ K] in
theorem positive_power
    (A : Matrix (Fin q) (Fin q) K)
    (hA : (SpectralFieldPresentation.realMatrix A).PosDef)
    (hG : (graph A).Connected)
    (hedge : ∀ i j, (graph A).Adj i j →
      0 < EntropyCompletion.matrixLog (SpectralFieldPresentation.realMatrix A) i j)
    (n : ℕ) (hn : 1 ≤ n) (i j : Fin q) :
    0 < matrixPowerRealFamily A n i j := by
  rw [matrixPowerRealFamily, SpectralProductZeros.realPower_eq_exp_smul_log _ hA]
  exact MatrixLogCoefficients.exp_positive_time_entry_pos _ (cfc_predicate Real.log _)
    hG hedge (n : ℝ) (by exact_mod_cast (Nat.zero_lt_of_lt hn)) i j

omit [FiniteDimensional ℚ K] in
theorem kernel_identities
    (A : Matrix (Fin q) (Fin q) K)
    (hA : (SpectralFieldPresentation.realMatrix A).PosDef)
    (hG : (graph A).Connected)
    (hedge : ∀ i j, (graph A).Adj i j →
      0 < EntropyCompletion.matrixLog (SpectralFieldPresentation.realMatrix A) i j)
    (x : ℚ) : ProductIdentities (matrixPowerRealFamily A)
      (fun i j => (DistanceKernelEvaluationMachines.matrix (K := K) (graph A) x i j : ℝ)) := by
  convert DistanceKernelProductIdentities.productIdentities
    (SpectralFieldPresentation.realMatrix A) hA hG hedge (x : ℝ) using 1
  all_goals try rfl

/-- A runtime positive rational distance kernel is reduced by a bounded
spectral interpolation batch, followed by physical path substitutions. -/
def uniformDistanceKernelStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin bt → Matrix (Fin q) (Fin q) K)
    (U : Fin ut → Fin q → K) (old : Fin bt)
    (hA : (SpectralFieldPresentation.realMatrix (M old)).PosDef)
    (hG : (graph (M old)).Connected)
    (hedge : ∀ i j, (graph (M old)).Adj i j →
      0 < EntropyCompletion.matrixLog (SpectralFieldPresentation.realMatrix (M old)) i j) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict (BitEncoding.rat.prod encoding).toFinEncoding
        (fun p : ℚ × MixedCode => 0 < p.1 ∧ p.2.PlanarValid (bt+1) ut))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid bt ut))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun p : {p : ℚ × MixedCode // 0 < p.1 ∧ p.2.PlanarValid (bt+1) ut} =>
        ParameterizedMatrixEvaluation.answer M U (fun _ => 1)
          (DistanceKernelEvaluationMachines.matrix (graph (M old))) p.val)
      (fun g : {g : MixedCode // g.PlanarValid bt ut} =>
        totalEvaluation M U (fun _ => 1) g.val) := by
  let first := spectralParameterStructuredFiniteQuery
    basis BitEncoding.rat (fun x : ℚ => 0 < x) M U (M old)
    (DistanceKernelEvaluationMachines.matrix (graph (M old)))
    hA (fun x _ => DistanceKernelEvaluationMachines.matrix_symm _ x)
    (DistanceKernelEvaluationMachines.fp_matrix basis _) 1 (by omega)
    (positive_power _ hA hG hedge)
    (fun x _ => kernel_identities _ hA hG hedge x)
  let second := UniformMatrixPowerSimulation.uniformPowerStructuredFiniteQuery
    basis M U old
  exact second.comp first

/-- Every positive integer squared distance-kernel matrix is available
uniformly through the original finite planar language. -/
def uniformSquareStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin bt → Matrix (Fin q) (Fin q) K)
    (U : Fin ut → Fin q → K) (old : Fin bt)
    (hA : (SpectralFieldPresentation.realMatrix (M old)).PosDef)
    (hG : (graph (M old)).Connected)
    (hedge : ∀ i j, (graph (M old)).Adj i j →
      0 < EntropyCompletion.matrixLog (SpectralFieldPresentation.realMatrix (M old)) i j) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict DynamicMatrixFamilySource.queryEncoding.toFinEncoding
        (fun p : ℕ × MixedCode => 1 ≤ p.1 ∧ p.2.PlanarValid (bt+1) ut))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid bt ut))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun p : {p : ℕ × MixedCode // 1 ≤ p.1 ∧ p.2.PlanarValid (bt+1) ut} =>
        DynamicMatrixFamilySource.answer M U (fun _ => 1)
          (fun n => DistanceKernelEvaluationMachines.matrix (graph (M old)) (n:ℚ)^2)
          p.val)
      (fun g : {g : MixedCode // g.PlanarValid bt ut} =>
        totalEvaluation M U (fun _ => 1) g.val) := by
  let first := UniformSquaredDistanceKernel.squaredStructuredFiniteQuery basis M U
    (DistanceKernelEvaluationMachines.matrix (graph (M old)))
  let second := uniformDistanceKernelStructuredFiniteQuery basis M U old hA hG hedge
  exact second.comp first

end PlanarHom.DistanceKernelAvailability
