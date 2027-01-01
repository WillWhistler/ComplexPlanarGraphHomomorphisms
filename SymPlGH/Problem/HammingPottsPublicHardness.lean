module

public import SymPlGH.Problem.Public.PublicMixedFiniteQuery
public import SymPlGH.Problem.Source.SourceFieldBatch
public import SymPlGH.Problem.GHPottsRationalPresentation
public import PlanarHom.FullLogarithmicProductIdentities
public import SymPlGH.Problem.Source.SourceHammingPottsToSourceBatch
public import SymPlGH.Problem.RealLanguagePublicFiniteQuery
public import SymPlGH.Problem.Potts.PottsPublicHardness
public import SymPlGH.Problem.TruthTableAdaptiveEmbedding
public import SymPlGH.Problem.StructuredOracleOutputSize
public import SymPlGH.Problem.Induction

/-! The certified Hamming/Potts source chain reaches the public GH hardness
predicate. Rational Potts inputs are converted to a mixed code in the source
real field, and the resulting mixed query is converted to the original public
presentation. The hardness transfer charges the adaptive oracle transcript. -/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement
open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open SymPlGH.Reduction.Exact
variable {K : IntermediateField ℚ ℝ} [FiniteDimensional ℚ K]
variable {dimension : ℕ}

/-- The public rational Potts problem uses the same plane graph as the
Potts tensor over any fixed finite real number field. -/
def rationalPottsToRealMixedFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K) (s : ℕ) :
    StructuredFiniteQuery
      publicInputBits.toFinEncoding
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 0))
      (numberFieldEncoding (rationalPositivePottsPresentation s).field.planarHomBasis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (value (rationalPositivePottsPresentation s))
      (fun g : {g : MixedCode // g.PlanarValid 1 0} =>
        totalEvaluation
          (fun _ : Fin 1 => (PlanarHom.FullLogarithmicProductIdentities.pottsMatrix :
            Matrix (Fin s) (Fin s) K))
          (fun u : Fin 0 => u.elim0) (fun _ => 1) g.val) := by
  let P := rationalPositivePottsPresentation s
  let U : Fin 0 → Fin s → ℚ := fun u => u.elim0
  let first := publicToOneLabelMixedFiniteQuery P
  let second := fieldDescentStructuredFiniteQuery
    P.field.planarHomBasis basis (Algebra.ofId ℚ K)
    (fun _ : Fin 1 => P.interaction.table)
    U (fun _ => 1)
  convert second.comp first using 1
  funext g
  dsimp only [P, U, rationalPositivePottsPresentation] at *
  congr 1
  case e_w => funext i; exact (map_one (Algebra.ofId ℚ K)).symm
  · funext label i j
    by_cases hij : i = j
    · simp only [PlanarHom.FullLogarithmicProductIdentities.pottsMatrix,
        hij, ↓reduceIte]
      exact (map_ofNat (Algebra.ofId ℚ K) 2).symm
    · simp only [PlanarHom.FullLogarithmicProductIdentities.pottsMatrix,
        hij, ↓reduceIte]
      exact (map_one (Algebra.ofId ℚ K)).symm
  · funext label
    exact label.elim0

end SymPlGH.GHStatement

namespace PlanarHom.HammingPottsToSource
open Complexity Complexity.MixedCode FiniteLanguageAliases
open HammingPottsProductIdentities HammingPottsFieldFamily CartesianGeometry
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Reduction.Exact
variable {K : IntermediateField ℚ ℝ} [FiniteDimensional ℚ K]
variable {q d bt ut dimension : ℕ}

/-- Costed public rational Potts evaluation reduces to the original
matrix and unary language under the explicit Hamming hypotheses. -/
def publicPottsStructuredFiniteQuery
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
      publicInputBits.toFinEncoding
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding
        (PlanarValid bt ut))
      (numberFieldEncoding (rationalPositivePottsPresentation s).field.planarHomBasis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (value (rationalPositivePottsPresentation s))
      (fun g : {g : MixedCode // g.PlanarValid bt ut} =>
        totalEvaluation M U (fun _ => 1) g.val) := by
  let first := SymPlGH.GHStatement.rationalPottsToRealMixedFiniteQuery basis s
  let second := structuredFiniteQuery basis M U old hA hG hedge sizes hsizes e s hs hoccurs
  exact second.comp first

end PlanarHom.HammingPottsToSource

namespace SymPlGH.GHStatement
open PlanarCounting.Statement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.AlgebraicProductInterpolation
open PlanarHom.HammingPottsProductIdentities
open PlanarHom.CartesianGeometry
open SymPlGH.Reduction.Exact

end SymPlGH.GHStatement
