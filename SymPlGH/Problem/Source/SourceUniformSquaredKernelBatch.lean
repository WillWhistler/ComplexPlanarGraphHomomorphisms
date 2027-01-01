/-
Adapted from `planar-homomorphisms-lean/PlanarHom/UniformSquaredDistanceKernel.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import SymPlGH.Reduction.SourceCertifiedBatchFiniteQuery
public import PlanarHom.UniformSquaredDistanceKernel

/-! A costed two-edge simulation of a runtime squared matrix label. -/

@[expose] public section

noncomputable section
namespace PlanarHom.UniformSquaredDistanceKernel
open Complexity Complexity.MixedCode FiniteLanguageAliases
open SymPlGH.Reduction.Exact
variable {K : Type} [Field K] [Algebra ℚ K]
variable {dimension q bt ut : ℕ}

/-- The structured finite query simulating a squared matrix label by two edges in series. -/
def squaredStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin bt → Matrix (Fin q) (Fin q) K)
    (U : Fin ut → Fin q → K)
    (F : ℚ → Matrix (Fin q) (Fin q) K) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict DynamicMatrixFamilySource.queryEncoding.toFinEncoding
        (fun p : ℕ × MixedCode => 1 ≤ p.1 ∧ p.2.PlanarValid (bt+1) ut))
      (SymPlGH.BitEncoding.restrict (BitEncoding.rat.prod encoding).toFinEncoding
        (fun p : ℚ × MixedCode => 0 < p.1 ∧ p.2.PlanarValid (bt+1) ut))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun p : {p : ℕ × MixedCode // 1 ≤ p.1 ∧ p.2.PlanarValid (bt+1) ut} =>
        DynamicMatrixFamilySource.answer M U (fun _ => 1)
          (fun n => F (n:ℚ)^2) p.val)
      (fun p : {p : ℚ × MixedCode // 0 < p.1 ∧ p.2.PlanarValid (bt+1) ut} =>
        ParameterizedMatrixEvaluation.answer M U (fun _ => 1) F p.val) := by
  apply sourceCertifiedPipelineFiniteQuery
    DynamicMatrixFamilySource.queryEncoding (BitEncoding.rat.prod encoding)
    BitEncoding.bits (numberFieldEncoding basis) (numberFieldEncoding basis)
    (fun p : ℕ × MixedCode => 1 ≤ p.1 ∧ p.2.PlanarValid (bt+1) ut)
    (fun p : ℚ × MixedCode => 0 < p.1 ∧ p.2.PlanarValid (bt+1) ut)
    (DynamicMatrixFamilySource.answer M U (fun _ => 1) (fun n => F (n:ℚ)^2))
    (ParameterizedMatrixEvaluation.answer M U (fun _ => 1) F)
    (prepare bt) ParameterizedPowerReduction.recover
    (fp_prepare bt) (ParameterizedPowerReduction.fp_recover basis)
  · intro p hp query hquery
    obtain rfl := List.mem_singleton.mp hquery
    refine ⟨?_, ParameterizedPowerReduction.query_planar p.2 hp.2 1⟩
    change (0:ℚ) < p.1
    exact_mod_cast (show 0 < p.1 by omega)
  · intro p hp
    have hv := ParameterizedPowerReduction.query_valid p.2 hp.2.1 1
    simp only [prepare, ParameterizedPowerReduction.recover,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      ParameterizedMatrixEvaluation.answer, DynamicMatrixFamilySource.answer,
      totalEvaluation_valid _ _ _ _ hp.2.1,
      totalEvaluation_valid _ _ _ _ hv]
    exact ParameterizedPowerReduction.evaluate_query p.2 hp.2.1 1 M (F (p.1:ℚ)) U

end PlanarHom.UniformSquaredDistanceKernel
