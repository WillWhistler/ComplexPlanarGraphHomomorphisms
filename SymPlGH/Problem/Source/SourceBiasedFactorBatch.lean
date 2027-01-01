/-
The factor algebra follows the copied
`PlanarHom/BooleanBiasedFactorReduction.lean`, adapted from
`planar-homomorphisms-lean` commit
`9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import SymPlGH.Problem.Source.SourceNormalizedRetentionBatch
public import SymPlGH.Problem.Source.SourceRetainedRootBatch
public import SymPlGH.Problem.Source.SourceHammingPottsJointBatch
public import PlanarHom.BooleanBiasedFactorReduction

/-!
# Costed extraction of a positive biased Boolean factor

The selected retained class is a tensor power of a positive biased
two-state matrix. One positive-root recovery and one fixed-label alias
take its one-label problem to the original finite planar palette.
-/

@[expose] public section

noncomputable section
open Classical

namespace PlanarHom.BooleanBiasedFactorReduction

open Complexity Complexity.MixedCode FiniteLanguageAliases BooleanTensorSpectral
open BooleanNormalizedRetention BooleanRetentionReduction
open BooleanSpectralCounts BooleanPDNormalization
open SymPlGH.Reduction.Exact

variable {K : IntermediateField ℚ ℝ} [FiniteDimensional ℚ K]
variable {b d q bt ut dimension : ℕ}

/-- A positive biased Boolean factor from a supplied normalized tensor
has a costed finite-query reduction to its original matrix palette. -/
theorem exists_biased_factor_structured
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin bt → Matrix (Fin q) (Fin q) K)
    (U : Fin ut → Fin q → K) (old : Fin bt)
    (e : Fin q ≃ (Fin d → Bool)) (γ : K) (hγ : 0 < (γ : ℝ))
    (cls : Fin d → Fin b) (θ w : Fin b → K)
    (hθ : ∀ i, 1 ≤ (θ i : ℝ))
    (hw : ∀ i, 0 < (w i : ℝ))
    (hw1 : ∀ i, (w i : ℝ) < 1)
    (hrep : Function.Injective (fun i => ((θ i : ℝ), (w i : ℝ))))
    (hsource : Matrix.reindex e e
        (SpectralFieldPresentation.realMatrix (M old)) =
      (γ : ℝ) • CubeTensorExponential.tensor
        (fun r => normalForm (θ (cls r) : ℝ) (w (cls r) : ℝ)))
    (g0 : Fin b) (hg0 : 1 < (θ g0 : ℝ))
    (hoccurs : ∃ r, cls r = g0) :
    ∃ B : Matrix Bool Bool K,
      (∀ i j, B i j = B j i) ∧
      (∀ i j, 0 < (B i j : ℝ)) ∧
      B false false ≠ B true true ∧
      B false false * B true true ≠ B false true ^ 2 ∧
      Nonempty (StructuredFiniteQuery
        (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
          (PlanarValid 1 0))
        (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
          (PlanarValid bt ut))
        (numberFieldEncoding basis).toFinEncoding
        (numberFieldEncoding basis).toFinEncoding
        (fun g : {g : MixedCode // g.PlanarValid 1 0} =>
          totalEvaluation (fun _ : Fin 1 => B)
            (fun u : Fin 0 => u.elim0) (fun _ => 1) g.val)
        (fun g : {g : MixedCode // g.PlanarValid bt ut} =>
          totalEvaluation M U (fun _ => 1) g.val)) := by
  obtain ⟨k, ⟨retention⟩⟩ := exists_retained_structured
    basis M U old e γ hγ cls θ w hθ hw hw1 hrep hsource g0 hg0 (1/2)
  let S := Finset.univ.filter (fun r => cls r = g0)
  have hS : S.Nonempty := by
    obtain ⟨r, hr⟩ := hoccurs
    exact ⟨r, by simp [S, hr]⟩
  let B := factor (θ g0) (w g0) k
  have hp := factor_properties (θ g0) (w g0) hg0 (hw g0) (hw1 g0) k
  refine ⟨B, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, ?_⟩
  have he : retained e cls (fun r => cValue (θ r) (2*k+1))
      (fun r => aValue (θ r) (2*k+1)) w g0 (1/2) =
      BooleanRetainedRootReduction.matrix e S B := by
    funext i j
    unfold retained BooleanRetainedRootReduction.matrix BooleanTensorSpectral.tensor
    apply Finset.prod_congr rfl
    intro r _
    by_cases hr : cls r = g0
    · simp [S, hr, B, factor]
    · simp [S, hr]
  rw [he] at retention
  let root := BooleanRetainedRootReduction.structuredFiniteQuery
    basis e S hS B (fun i j => (hp.2.1 i j).le)
  let joint := HammingPottsToSource.toJointTargetStructuredFiniteQuery
    basis M U (BooleanRetainedRootReduction.matrix e S B)
  exact ⟨retention.comp (joint.comp root)⟩

end PlanarHom.BooleanBiasedFactorReduction
