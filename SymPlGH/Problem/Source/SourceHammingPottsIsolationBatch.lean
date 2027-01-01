/-
Adapted from `planar-homomorphisms-lean/PlanarHom/HammingPottsIsolationReduction.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import SymPlGH.Problem.Source.SourceDistanceKernelBatch
public import SymPlGH.Problem.Source.SourceFixedSpectralBatch
public import PlanarHom.HammingPottsIsolationReduction

/-! A costed interpolation batch isolating a selected Hamming coordinate. -/

@[expose] public section

noncomputable section
namespace PlanarHom.HammingPottsIsolationReduction
open Complexity Complexity.MixedCode FiniteLanguageAliases EffectiveProductTransfer
open HammingPottsProductIdentities HammingPottsFieldFamily CartesianGeometry
open SymPlGH.Reduction.Exact
variable {K : IntermediateField ℚ ℝ} [FiniteDimensional ℚ K]
variable {q d bt ut dimension : ℕ}

/-- The selected Potts tensor is obtained from the original companion
language by a uniformly bounded polynomial-family sample. -/
def isolationStructuredFiniteQuery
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
    (s : ℕ) (hs : 2 ≤ s) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid (bt+1) ut))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid bt ut))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid (bt+1) ut} =>
        totalEvaluation (appendOne M (targetK sizes s e.toEquiv)) U
          (fun _ => 1) g.val)
      (fun g : {g : MixedCode // g.PlanarValid bt ut} =>
        totalEvaluation M U (fun _ => 1) g.val) := by
  have hfamily : polynomialFamily (family (K := K) sizes e.toEquiv) =
      (fun n : ℕ => DistanceKernelEvaluationMachines.matrix (K := K)
        (DistanceKernelAvailability.graph (M old)) (n:ℚ)^2) := by
    funext n
    exact family_nat_value sizes _ e n
  have hsource := DistanceKernelAvailability.uniformSquareStructuredFiniteQuery
    basis M U old hA hG hedge
  rw [← hfamily] at hsource
  let F := family (K := K) sizes e.toEquiv
  let B := targetK (K := K) sizes s e.toEquiv
  let n₀ := 1
  let c := polynomialCandidateCount q (2*d)
  have hF : FP BitEncoding.unaryNat
      ((numberFieldEncoding basis).vector (q*q))
      (fun n => binaryAlphabet (polynomialFamily F n)) := by
    exact FixedFieldPolynomialMachines.fp_polynomialFamily basis
      (fun x : Fin (q*q) => F (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2)
  have hNonzero : ∀ n, n₀ ≤ n → ∀ i j, polynomialFamily F n i j ≠ 0 := by
    intro n hn i j hz
    have hp : 0 < polynomialRealFamily F n i j := by
      rw [realFamily_eq]
      have hnreal : (0 : ℝ) < (n : ℝ) := by
        exact_mod_cast (show 0 < n by omega)
      exact squareFamily_positive sizes hsizes hnreal _ _
    rw [← polynomialFamily_coe, hz] at hp
    exact lt_irrefl 0 hp
  have hSample : ∀ m, ∃ j < c.eval m,
      ExponentProductTables.CompatibleAt
        (binaryAlphabet (polynomialFamily F (n₀+j))) (binaryAlphabet B) m := by
    apply polynomial_samples F B (2*d) n₀
      (family_degree sizes e.toEquiv)
    · intro t i j
      rw [realFamily_eq, realFamily_eq]
      exact squareFamily_symmetric sizes t (e i) (e j)
    · intro i j
      apply K.val.injective
      change (B i j : ℝ) = (B j i : ℝ)
      rw [targetK_real, targetK_real]
      exact target_symmetric sizes s (e i) (e j)
    · have hreal : polynomialRealFamily F =
          (fun t i j => squareFamily sizes t (e i) (e j)) := by
        funext t i j
        exact realFamily_eq sizes e.toEquiv t i j
      have htarget : (fun i j => (B i j : ℝ)) =
          (fun i j => target sizes s (e i) (e j)) := by
        funext i j
        exact targetK_real sizes s e.toEquiv i j
      rw [hreal, htarget]
      exact productIdentities sizes hsizes hs e.toEquiv
  have hfirst := RestrictedFixedSpectralTransfer.fixedSpectralStructuredFiniteQuery
    basis M U (fun _ => 1) (polynomialFamily F) B
    (PlanarValid (bt+1) ut)
    (fun g hg => hg.1)
    (fun g hg n => hg.parallelLabel bt n)
    n₀ (by omega) c hF hNonzero hSample
  exact hsource.comp hfirst

end PlanarHom.HammingPottsIsolationReduction
