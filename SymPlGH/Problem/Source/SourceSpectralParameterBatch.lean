/-
Adapted from `planar-homomorphisms-lean/PlanarHom/UniformFixedFieldTransfer.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import SymPlGH.Problem.Source.SourceParameterizedInterpolationBatch
public import PlanarHom.UniformFixedFieldTransfer

/-! A costed spectral-family interpolation with a runtime target parameter. -/

@[expose] public section

noncomputable section
namespace PlanarHom.EffectiveProductTransfer
open Complexity Complexity.MixedCode FiniteLanguageAliases
open SymPlGH.Reduction.Exact
variable {K : IntermediateField ℚ ℝ} [FiniteDimensional ℚ K]
variable {X : Type} {q bt ut dimension : ℕ}

/-- The parameter word and original planar graph determine a bounded batch
of positive integer powers of a fixed positive-definite matrix. -/
def spectralParameterStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (ex : BitEncoding X) (allowed : X → Prop)
    (M : Fin bt → Matrix (Fin q) (Fin q) K)
    (U : Fin ut → Fin q → K)
    (A : Matrix (Fin q) (Fin q) K)
    (B : X → Matrix (Fin q) (Fin q) K)
    (hA : (SpectralFieldPresentation.realMatrix A).PosDef)
    (hBsym : ∀ x, allowed x → ∀ i j, B x i j = B x j i)
    (hB : FP ex ((numberFieldEncoding basis).vector (q*q))
      (fun x => binaryAlphabet (B x)))
    (n₀ : ℕ) (hn₀ : 1 ≤ n₀)
    (hpositive : ∀ n, n₀ ≤ n → ∀ i j, 0 < matrixPowerRealFamily A n i j)
    (hidentity : ∀ x, allowed x → ProductIdentities
      (matrixPowerRealFamily A) (fun i j => (B x i j : ℝ))) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict (ex.prod encoding).toFinEncoding
        (fun p : X × MixedCode => allowed p.1 ∧ p.2.PlanarValid (bt+1) ut))
      (SymPlGH.BitEncoding.restrict DynamicMatrixFamilySource.queryEncoding.toFinEncoding
        (fun p : ℕ × MixedCode => 1 ≤ p.1 ∧ p.2.PlanarValid (bt+1) ut))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun p : {p : X × MixedCode // allowed p.1 ∧ p.2.PlanarValid (bt+1) ut} =>
        ParameterizedMatrixEvaluation.answer M U (fun _ => 1) B p.val)
      (fun p : {p : ℕ × MixedCode // 1 ≤ p.1 ∧ p.2.PlanarValid (bt+1) ut} =>
        DynamicMatrixFamilySource.answer M U (fun _ => 1) (fun n => A ^ n) p.val) := by
  apply ParameterizedMatrixFamilyReduction.interpolationStructuredFiniteQuery
    basis ex M U (fun _ => 1) (fun n => A ^ n) B allowed n₀ hn₀
    (spectralCandidateCount q
      (Nat.card (spectrum ℝ (SpectralFieldPresentation.realMatrix A))))
  · exact SpectralPowerEvaluationMachines.fp_matrixPowers basis A hA.1
  · exact hB
  · intro n hn i j hz
    have hp := hpositive n hn i j
    rw [← matrixPowerFamily_coe A hA.1, hz] at hp
    exact lt_irrefl 0 hp
  · intro x hx
    exact spectral_samples A (B x) hA n₀ (hBsym x hx) (hidentity x hx)

end PlanarHom.EffectiveProductTransfer
