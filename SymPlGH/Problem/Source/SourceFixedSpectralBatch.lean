/-
Adapted from `planar-homomorphisms-lean/PlanarHom/RestrictedFixedSpectralTransfer.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import SymPlGH.Reduction.SourceCertifiedBatchFiniteQuery
public import PlanarHom.RestrictedFixedSpectralTransfer
public import PlanarHom.DynamicMatrixFamilyRecovery

@[expose] public section

noncomputable section
/-! A fixed-target spectral sample and its Lagrange recovery are charged as
one certified batch of dynamic matrix-family queries. -/
namespace PlanarHom.RestrictedFixedSpectralTransfer
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases
open PlanarHom.DynamicMatrixFamilyPreparation
open SymPlGH.Reduction.Exact
variable {K : Type} [Field K] [Algebra ℚ K] [DecidableEq K]
variable {dimension q bt ut : ℕ}

/-- Recover the target append from a bounded compatible source sample,
retaining the supplied graph restriction and every exact answer bit. -/
def fixedSpectralStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin bt → Matrix (Fin q) (Fin q) K)
    (U : Fin ut → Fin q → K) (w : Fin q → K)
    (F : ℕ → Matrix (Fin q) (Fin q) K)
    (B : Matrix (Fin q) (Fin q) K)
    (H : MixedCode → Prop)
    (hvalid : ∀ g, H g → g.Valid (bt + 1) ut)
    (hparallel : ∀ g, H g → ∀ s, H (g.parallelLabel bt s))
    (n₀ : ℕ) (hn₀ : 1 ≤ n₀) (c : Polynomial ℕ)
    (hF : FP BitEncoding.unaryNat
      ((numberFieldEncoding basis).vector (q*q))
      (fun n => binaryAlphabet (F n)))
    (hNonzero : ∀ n, n₀ ≤ n → ∀ i j, F n i j ≠ 0)
    (hSample : ∀ m, ∃ j < c.eval m,
      ExponentProductTables.CompatibleAt
        (binaryAlphabet (F (n₀ + j))) (binaryAlphabet B) m) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding H)
      (SymPlGH.BitEncoding.restrict
        DynamicMatrixFamilySource.queryEncoding.toFinEncoding
        (fun p : ℕ × MixedCode => 1 ≤ p.1 ∧ H p.2))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // H g} =>
        totalEvaluation (appendOne M B) U w g.val)
      (fun p : {p : ℕ × MixedCode // 1 ≤ p.1 ∧ H p.2} =>
        DynamicMatrixFamilySource.answer M U w F p.val) := by
  apply sourceCertifiedPipelineFiniteQuery
    encoding DynamicMatrixFamilySource.queryEncoding
    (tableEncoding basis) (numberFieldEncoding basis) (numberFieldEncoding basis)
    H (fun p : ℕ × MixedCode => 1 ≤ p.1 ∧ H p.2)
    (totalEvaluation (appendOne M B) U w)
    (DynamicMatrixFamilySource.answer M U w F)
    (preparation F B n₀ c bt)
    MaterializedLagrangeRecoveryMachines.recover
    (fp_preparation basis F B n₀ c bt hF)
    (MaterializedLagrangeRecoveryMachines.fp_recover basis)
  · intro g hg p hp
    obtain ⟨s, hs, _, rfl⟩ := query_mem hp
    have hsample := sample_spec F B n₀ c bt g (hSample _)
    exact ⟨hn₀.trans hsample.1, hparallel g hg s⟩
  · intro g hg
    rw [DynamicMatrixFamilyRecovery.preparation_recovery_correct
      M U w F B n₀ c hNonzero hSample g (hvalid g hg)]
    exact (totalEvaluation_valid (appendOne M B) U w g (hvalid g hg)).symm

end PlanarHom.RestrictedFixedSpectralTransfer
