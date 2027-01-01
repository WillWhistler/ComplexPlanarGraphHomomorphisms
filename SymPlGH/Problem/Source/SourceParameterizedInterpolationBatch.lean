/-
Adapted from `planar-homomorphisms-lean/PlanarHom/ParameterizedMatrixFamilyReduction.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import SymPlGH.Reduction.SourceCertifiedBatchFiniteQuery
public import PlanarHom.ParameterizedMatrixFamilyReduction

/-! A costed parameterized matrix-family interpolation batch. -/

@[expose] public section

noncomputable section
namespace PlanarHom.ParameterizedMatrixFamilyReduction
open Complexity Complexity.MixedCode FiniteLanguageAliases
open SymPlGH.Reduction.Exact
variable {X K : Type} [Field K] [Algebra ℚ K] [DecidableEq K]
variable {dimension q bt ut : ℕ}

/-- The structured finite query interpolating a parameterized matrix family from its integer
    members. -/
def interpolationStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K) (ex : BitEncoding X)
    (M : Fin bt → Matrix (Fin q) (Fin q) K) (U : Fin ut → Fin q → K) (w : Fin q → K)
    (F : ℕ → Matrix (Fin q) (Fin q) K) (B : X → Matrix (Fin q) (Fin q) K)
    (allowed : X → Prop) (n₀ : ℕ) (hn₀ : 1 ≤ n₀) (c : Polynomial ℕ)
    (hF : FP BitEncoding.unaryNat ((numberFieldEncoding basis).vector (q*q))
      (fun n => binaryAlphabet (F n)))
    (hB : FP ex ((numberFieldEncoding basis).vector (q*q))
      (fun x => binaryAlphabet (B x)))
    (hNonzero : ∀ n, n₀ ≤ n → ∀ i j, F n i j ≠ 0)
    (hSample : ∀ x, allowed x → ∀ m, ∃ j < c.eval m,
      ExponentProductTables.CompatibleAt (binaryAlphabet (F (n₀+j)))
        (binaryAlphabet (B x)) m) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict (ex.prod encoding).toFinEncoding
        (fun p : X × MixedCode => allowed p.1 ∧ p.2.PlanarValid (bt+1) ut))
      (SymPlGH.BitEncoding.restrict DynamicMatrixFamilySource.queryEncoding.toFinEncoding
        (fun p : ℕ × MixedCode => 1 ≤ p.1 ∧ p.2.PlanarValid (bt+1) ut))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun p : {p : X × MixedCode // allowed p.1 ∧ p.2.PlanarValid (bt+1) ut} =>
        ParameterizedMatrixEvaluation.answer M U w B p.val)
      (fun p : {p : ℕ × MixedCode // 1 ≤ p.1 ∧ p.2.PlanarValid (bt+1) ut} =>
        DynamicMatrixFamilySource.answer M U w F p.val) := by
  apply sourceCertifiedPipelineFiniteQuery
    (ex.prod encoding) DynamicMatrixFamilySource.queryEncoding
    (DynamicMatrixFamilyPreparation.tableEncoding basis)
    (numberFieldEncoding basis) (numberFieldEncoding basis)
    (fun p : X × MixedCode => allowed p.1 ∧ p.2.PlanarValid (bt+1) ut)
    (fun p : ℕ × MixedCode => 1 ≤ p.1 ∧ p.2.PlanarValid (bt+1) ut)
    (ParameterizedMatrixEvaluation.answer M U w B)
    (DynamicMatrixFamilySource.answer M U w F)
    (ParameterizedMatrixFamilyPreparation.preparation F B n₀ c bt)
    MaterializedLagrangeRecoveryMachines.recover
    (ParameterizedMatrixFamilyPreparation.fp_preparation basis ex F B n₀ c bt hF hB)
    (MaterializedLagrangeRecoveryMachines.fp_recover basis)
  · intro p hp query hquery
    obtain ⟨h, _, _, rfl⟩ := DynamicMatrixFamilyPreparation.query_mem hquery
    have hs := DynamicMatrixFamilyPreparation.sample_spec F (B p.1) n₀ c bt p.2
      (hSample p.1 hp.1 _)
    exact ⟨hn₀.trans hs.1, hp.2.parallelLabel bt h⟩
  · intro p hp
    change MaterializedLagrangeRecoveryMachines.recover
      ((DynamicMatrixFamilyPreparation.preparation F (B p.1) n₀ c bt p.2).1,
        (DynamicMatrixFamilyPreparation.preparation F (B p.1) n₀ c bt p.2).2.map
          (DynamicMatrixFamilySource.answer M U w F)) =
      totalEvaluation (appendOne M (B p.1)) U w p.2
    rw [DynamicMatrixFamilyRecovery.preparation_recovery_correct M U w F (B p.1)
      n₀ c hNonzero (hSample p.1 hp.1) p.2 hp.2.1]
    exact (totalEvaluation_valid _ _ _ _ hp.2.1).symm

end PlanarHom.ParameterizedMatrixFamilyReduction
