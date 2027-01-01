/-
Adapted from `planar-homomorphisms-lean/PlanarHom/AvailableClosedFamilyCube.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import SymPlGH.Problem.CostedHammingPottsHardness
public import PlanarHom.AvailableClosedFamilyCube

/-! The ordinary costed family has a common cube chart under public GH
nonhardness. The maximum and Hamming factorization use the source's proved
closed-family theorems; the coordinate-size step uses the costed public
Potts reduction. -/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement
set_option backward.isDefEq.respectTransparency false
open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.AlgebraicProductInterpolation
open PlanarHom.AlgebraicProductInterpolation.RealLanguage
open PlanarHom.ClosedMatrixFamily
open PlanarHom.LogarithmicSupport
open PlanarHom.Boolean PlanarHom.CartesianGeometry
open PlanarHom.TypedBipartiteContext
open PlanarHom.TypedBipartiteSpectral
open Classical

/-- The distance-kernel graph uses the logarithmic support of the real
matrix represented by the fixed number field. -/
theorem distanceKernelGraph_eq_logSupport
    {K : IntermediateField ℚ ℝ} {q : ℕ}
    (A : Matrix (Fin q) (Fin q) K) :
    PlanarHom.DistanceKernelAvailability.graph A =
      logSupport (PlanarHom.SpectralFieldPresentation.realMatrix A) := by
  ext i j
  rfl

/-- If the original public GH presentation is not Turing-hard, every
coordinate of a maximum Hamming graph has size two, yielding the common
cube chart for the ordinary costed family. -/
theorem ordinaryCostedFamily_commonCube_of_publicNonhard
    {q : ℕ} (P : Presentation q) (L : RealLanguage q 1 0)
    (φ : L.field →ₐ[ℚ] P.field.K)
    (hM : ∀ i j, φ (L.matricesK 0 i j) = P.interaction.table i j)
    (hw : ∀ i, φ (L.weightsK i) = 1)
    (hunit : ∀ i, L.weights i = 1)
    (hne : ∃ H, Admissible L.ordinaryCostedFamily H)
    (hnot : ¬ IsTuringHard P) :
    Nonempty (CommonCubeChart L.ordinaryCostedFamily) := by
  let S := L.ordinaryCostedFamily
  let hA := L.ordinaryCostedFamily_algebraic
  let ht := L.ordinaryCostedFamily_effective
  let hg := L.ordinaryCostedFamily_gadgets
  obtain ⟨N, hN, hmax, hconn, hpos⟩ := lemma41 S hA hne
  obtain ⟨d, sizes, hsizes, ⟨e⟩⟩ :=
    lemma47 S hA ht hg.toPlanarGadgetClosed N hN hmax
  let V := ordinaryCostedUnitLanguage L N hN.mem
  have hreal : PlanarHom.SpectralFieldPresentation.realMatrix (V.matricesK 0) = N := by
    ext i j
    exact V.matricesK_coe 0 i j
  have hgraph : PlanarHom.DistanceKernelAvailability.graph (V.matricesK 0) =
      logSupport N := by
    rw [distanceKernelGraph_eq_logSupport, hreal]
  have hvA : (PlanarHom.SpectralFieldPresentation.realMatrix (V.matricesK 0)).PosDef := by
    rw [hreal]
    exact hN.posDef
  have hvG : (PlanarHom.DistanceKernelAvailability.graph (V.matricesK 0)).Connected := by
    rw [hgraph]
    exact hconn
  have hvedge : ∀ i j, (PlanarHom.DistanceKernelAvailability.graph (V.matricesK 0)).Adj i j →
      0 < PlanarHom.EntropyCompletion.matrixLog
        (PlanarHom.SpectralFieldPresentation.realMatrix (V.matricesK 0)) i j := by
    intro i j hij
    rw [hgraph] at hij
    rw [hreal]
    exact hpos i j hij
  have ve : PlanarHom.DistanceKernelAvailability.graph (V.matricesK 0) ≃g
      hammingGraph (fun r => Fin (sizes r)) := by
    rw [hgraph]
    exact e
  have hsmall := costedHammingCoordinateSizes_le_two_of_notTuringHard
    P L φ hM hw hunit N hN.mem hvA hvG hvedge sizes hsizes ve hnot
  have hbinary : ∀ r, sizes r = 2 := by
    intro r
    have := hsizes r
    have := hsmall r
    omega
  let ebool : ∀ r, Fin (sizes r) ≃ Bool :=
    fun r => (finCongr (hbinary r)).trans finTwoEquiv
  exact ⟨⟨d, N, hN, hmax, hpos, e.trans (hammingGraph_congr ebool)⟩⟩

end SymPlGH.GHStatement
