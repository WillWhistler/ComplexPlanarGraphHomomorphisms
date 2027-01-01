module

public import SymPlGH.Problem.HammingPottsPublicHardness
public import SymPlGH.Problem.Ordinary.OrdinaryCostedPublicFiniteQuery
public import SymPlGH.Problem.Ordinary.OrdinaryCostedPublicHardness

/-! A selected matrix in the ordinary costed closed family has a certified
public hardness transfer whenever its positive logarithmic support is a
Hamming graph with a coordinate of size at least three. This route reads the
selected matrix through its generated real field and the contextual
access to the original palette. -/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement
open PlanarCounting.Statement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.TypedBipartiteContext
open PlanarHom.TypedBipartiteSpectral
open PlanarHom.AlgebraicProductInterpolation
open PlanarHom.AlgebraicProductInterpolation.RealLanguage
open PlanarHom.HammingPottsProductIdentities
open PlanarHom.CartesianGeometry
open SymPlGH.Reduction.Exact

/-- The rational public Potts hard point reaches a selected costed-family
matrix and then the original public GH problem. -/
def costedHammingPottsFiniteQuery
    {q d : ℕ} (P : Presentation q) (L : RealLanguage q 1 0)
    (φ : L.field →ₐ[ℚ] P.field.K)
    (hM : ∀ i j, φ (L.matricesK 0 i j) = P.interaction.table i j)
    (hw : ∀ i, φ (L.weightsK i) = 1)
    (hunit : ∀ i, L.weights i = 1)
    (N : Matrix (Fin q) (Fin q) ℝ)
    (hN : N ∈ L.ordinaryCostedFamily)
    (hA : (PlanarHom.SpectralFieldPresentation.realMatrix
      ((ordinaryCostedUnitLanguage L N hN).matricesK 0)).PosDef)
    (hG : (PlanarHom.DistanceKernelAvailability.graph
      ((ordinaryCostedUnitLanguage L N hN).matricesK 0)).Connected)
    (hedge : ∀ i j, (PlanarHom.DistanceKernelAvailability.graph
      ((ordinaryCostedUnitLanguage L N hN).matricesK 0)).Adj i j →
      0 < PlanarHom.EntropyCompletion.matrixLog
        (PlanarHom.SpectralFieldPresentation.realMatrix
          ((ordinaryCostedUnitLanguage L N hN).matricesK 0)) i j)
    (sizes : Fin d → ℕ) (hsizes : ∀ r, 2 ≤ sizes r)
    (e : PlanarHom.DistanceKernelAvailability.graph
      ((ordinaryCostedUnitLanguage L N hN).matricesK 0) ≃g
      hammingGraph (fun r => Fin (sizes r)))
    (s : ℕ) (hs : 2 ≤ s) (hoccurs : ∃ r, sizes r = s) :
    StructuredFiniteQuery publicInputBits.toFinEncoding publicInputBits.toFinEncoding
      (numberFieldEncoding (rationalPositivePottsPresentation s).field.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (value (rationalPositivePottsPresentation s)) (value P) := by
  let V := ordinaryCostedUnitLanguage L N hN
  let first := PlanarHom.HammingPottsToSource.publicPottsStructuredFiniteQuery
    V.basis V.matricesK V.unariesK (0 : Fin 1) hA hG hedge
    sizes hsizes e s hs hoccurs
  let tail := ordinaryCostedFamilyToPublicFiniteQuery P L φ hM hw hunit N hN
  have hweights : V.weightsK = (fun _ => 1) :=
    V.weightsK_eq_one (fun _ => rfl)
  have tail' : StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid 1 0))
      publicInputBits.toFinEncoding
      (numberFieldEncoding V.basis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (fun g : {g : MixedCode // g.PlanarValid 1 0} =>
        totalEvaluation V.matricesK V.unariesK (fun _ => 1) g.val)
      (value P) := by
    convert tail using 1
    funext g
    rw [hweights]
  exact tail'.comp first

/-- A Hamming coordinate of size at least three is a public hard point
for the original palette under the stated costed-access hypotheses. -/
theorem costedHammingPotts_isTuringHard
    {q d : ℕ} (P : Presentation q) (L : RealLanguage q 1 0)
    (φ : L.field →ₐ[ℚ] P.field.K)
    (hM : ∀ i j, φ (L.matricesK 0 i j) = P.interaction.table i j)
    (hw : ∀ i, φ (L.weightsK i) = 1)
    (hunit : ∀ i, L.weights i = 1)
    (N : Matrix (Fin q) (Fin q) ℝ)
    (hN : N ∈ L.ordinaryCostedFamily)
    (hA : (PlanarHom.SpectralFieldPresentation.realMatrix
      ((ordinaryCostedUnitLanguage L N hN).matricesK 0)).PosDef)
    (hG : (PlanarHom.DistanceKernelAvailability.graph
      ((ordinaryCostedUnitLanguage L N hN).matricesK 0)).Connected)
    (hedge : ∀ i j, (PlanarHom.DistanceKernelAvailability.graph
      ((ordinaryCostedUnitLanguage L N hN).matricesK 0)).Adj i j →
      0 < PlanarHom.EntropyCompletion.matrixLog
        (PlanarHom.SpectralFieldPresentation.realMatrix
          ((ordinaryCostedUnitLanguage L N hN).matricesK 0)) i j)
    (sizes : Fin d → ℕ) (hsizes : ∀ r, 2 ≤ sizes r)
    (e : PlanarHom.DistanceKernelAvailability.graph
      ((ordinaryCostedUnitLanguage L N hN).matricesK 0) ≃g
      hammingGraph (fun r => Fin (sizes r)))
    (s : ℕ) (hs : 3 ≤ s) (hoccurs : ∃ r, sizes r = s) :
    IsTuringHard P := by
  let reduction := costedHammingPottsFiniteQuery P L φ hM hw hunit
    N hN hA hG hedge sizes hsizes e s (by omega) hoccurs
  apply (isTuringHard_iff_structuredGHAdaptive P).mpr
  intro problem
  obtain ⟨outer⟩ :=
    (isTuringHard_iff_structuredGHAdaptive
      (rationalPositivePottsPresentation s)).mp
      (rationalPositivePotts_isTuringHard s hs) problem
  exact ⟨outer.compOfOracleOutputSize reduction ([] : List Bool)
    (ghFieldValue_polynomialOutputSize P)⟩

/-- Under public nonhardness, every coordinate of an available Hamming
matrix has size at most two. -/
theorem costedHammingCoordinateSizes_le_two_of_notTuringHard
    {q d : ℕ} (P : Presentation q) (L : RealLanguage q 1 0)
    (φ : L.field →ₐ[ℚ] P.field.K)
    (hM : ∀ i j, φ (L.matricesK 0 i j) = P.interaction.table i j)
    (hw : ∀ i, φ (L.weightsK i) = 1)
    (hunit : ∀ i, L.weights i = 1)
    (N : Matrix (Fin q) (Fin q) ℝ)
    (hN : N ∈ L.ordinaryCostedFamily)
    (hA : (PlanarHom.SpectralFieldPresentation.realMatrix
      ((ordinaryCostedUnitLanguage L N hN).matricesK 0)).PosDef)
    (hG : (PlanarHom.DistanceKernelAvailability.graph
      ((ordinaryCostedUnitLanguage L N hN).matricesK 0)).Connected)
    (hedge : ∀ i j, (PlanarHom.DistanceKernelAvailability.graph
      ((ordinaryCostedUnitLanguage L N hN).matricesK 0)).Adj i j →
      0 < PlanarHom.EntropyCompletion.matrixLog
        (PlanarHom.SpectralFieldPresentation.realMatrix
          ((ordinaryCostedUnitLanguage L N hN).matricesK 0)) i j)
    (sizes : Fin d → ℕ) (hsizes : ∀ r, 2 ≤ sizes r)
    (e : PlanarHom.DistanceKernelAvailability.graph
      ((ordinaryCostedUnitLanguage L N hN).matricesK 0) ≃g
      hammingGraph (fun r => Fin (sizes r)))
    (hnot : ¬ IsTuringHard P) :
    ∀ r, sizes r ≤ 2 := by
  intro r
  by_contra hlarge
  have hthree : 3 ≤ sizes r := by omega
  exact hnot (costedHammingPotts_isTuringHard P L φ hM hw hunit N hN
    hA hG hedge sizes hsizes e (sizes r) hthree ⟨r, rfl⟩)

end SymPlGH.GHStatement
