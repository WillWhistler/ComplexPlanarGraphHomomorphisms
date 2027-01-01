module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixNonnegativeRationalTwoStateHardRegion
public import SymPlGH.Problem.GraphMatrix.GraphMatrixZeroAwareCompanionValue
public import SymPlGH.Problem.GraphMatrix.GraphMatrixSeriesSquareExactReduction
public import SymPlGH.Problem.Planar.PlanarPottsFixedScalarExpansionAlgebra
public import SymPlGH.Problem.Ising.IsingEdgePolynomial
public import SymPlGH.Problem.Planar.PlanarHomAnswerWriter
public import SymPlGH.Bridge.PresentationComplexEmbedding

/-!
# Hardness of the unrestricted zero-field Ising sum

Each edge has weight one when its endpoint colours agree and fixed
weight `w` otherwise. A non-torsion weight has the same entry-product
relations as the hard rational weight two. At a root of unity outside
the fourth roots, subdividing every edge produces, up to a uniform
nonzero scalar, weight `2w / (1 + w^2)`. This weight has infinite
multiplicative order, so the same interpolation applies.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Statement SymPlGH.Reduction.Exact

private def isingWeightTable {K : Type*} [One K] (weight : K) : Matrix (Fin 2) (Fin 2) K :=
  fun first second => if first = second then 1 else weight

private theorem list_prod_isingWeightTable {K : Type*} [CommMonoid K] (weight : K)
    (pairs : List (Fin 2 × Fin 2)) :
    (pairs.map (fun pair => isingWeightTable weight pair.1 pair.2)).prod =
      weight ^ (pairs.filter (fun pair => decide (pair.1 ≠ pair.2))).length := by
  induction pairs with
  | nil => simp
  | cons pair rest ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.filter_cons]
    by_cases heq : pair.1 = pair.2
    · simp [isingWeightTable, heq]
    · simp [isingWeightTable, heq, pow_succ, mul_comm]

private theorem isingWeightTable_preservesProductRelations {K : Type*} [Field K]
    (weight companion : K) (hpowers : Function.Injective (fun k : ℕ => weight ^ k)) :
    PreservesEntryProductRelations (isingWeightTable weight) (isingWeightTable companion) := by
  intro left right heq
  simp only [list_prod_isingWeightTable] at heq ⊢
  rw [hpowers heq]

private theorem unrestricted_ising_weight_two_hard {d : ℕ} (P : Presentation d) :
    GraphMatrixStructuredSharpPComplete (P.graphDomain 2) (isingWeightTable (2 : P.K)) := by
  have hard := nonnegativeRationalTwoStateStructuredSharpPComplete_exactField P 1 2 1
    (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by norm_num)
  have table : (fun i j => (positiveRationalTwoStateMatrix 1 2 1 i j : P.K)) =
      isingWeightTable (2 : P.K) := by
    funext i j
    fin_cases i <;> fin_cases j <;> norm_num [positiveRationalTwoStateMatrix, isingWeightTable]
  rwa [table] at hard

private theorem unrestrictedIsingHard_of_distinctPowers {d : ℕ} (P : Presentation d)
    (weight : P.K) (hweight : weight ≠ 0) (hpowers : Function.Injective (fun k : ℕ => weight ^ k)) :
    GraphMatrixStructuredSharpPComplete (P.graphDomain 2) (isingWeightTable weight) := by
  let Q := P.graphDomain 2
  have hzero (i j : Fin 2) (h : isingWeightTable weight i j = 0) :
      isingWeightTable (2 : P.K) i j = 0 := by
    by_cases hij : i = j <;> simp [isingWeightTable, hij, hweight] at h
  let query := graphCompanionValueFiniteQueryOfZero Q
    (isingWeightTable weight) (isingWeightTable (2 : P.K))
    (isingWeightTable_preservesProductRelations weight 2 hpowers) hzero
  intro problem
  obtain ⟨initial⟩ := unrestricted_ising_weight_two_hard P problem
  exact ⟨query.comp initial⟩

private theorem norm_eq_one_of_finite_image {K : Type*} [Field K] (realize : K →+* ℂ)
    {weight : K} (hfinite : IsOfFinOrder weight) : ‖realize weight‖ = 1 := by
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfinite
  apply Complex.norm_eq_one_of_pow_eq_one (n := n) _ hn.ne'
  rw [← map_pow, hpow, map_one]

private theorem isingSquareDenominator_ne_zero {K : Type*} [Field K] (weight : K)
    (hfour : weight ^ 4 ≠ 1) : 1 + weight ^ 2 ≠ 0 := by
  intro hzero
  have hneg : weight ^ 2 = -1 := eq_neg_of_add_eq_zero_right hzero
  apply hfour
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hneg, neg_sq, one_pow]

private theorem isingSeriesWeight_not_finite {K : Type*} [Field K] (realize : K →+* ℂ)
    (weight : K) (hfinite : IsOfFinOrder weight) (hfour : weight ^ 4 ≠ 1) :
    ¬ IsOfFinOrder (2 * weight / (1 + weight ^ 2)) := by
  intro hseriesFinite
  let z := realize weight
  let u := realize (2 * weight / (1 + weight ^ 2))
  have hz : ‖z‖ = 1 := norm_eq_one_of_finite_image realize hfinite
  have hu : ‖u‖ = 1 := norm_eq_one_of_finite_image realize hseriesFinite
  have product : u * (1 + z ^ 2) = 2 * z := by
    have h := congrArg realize (div_mul_cancel₀ (2 * weight)
      (isingSquareDenominator_ne_zero weight hfour))
    simpa only [z, u, map_mul, map_add, map_pow, map_one, map_ofNat] using h
  have hnorm := congrArg norm product
  rw [norm_mul, hu, one_mul, norm_mul, hz, mul_one] at hnorm
  have hplus : Complex.normSq (1 + z ^ 2) = 4 := by
    rw [← Complex.sq_norm, hnorm]
    norm_num
  have hsquare : Complex.normSq (z ^ 2) = 1 := by
    rw [← Complex.sq_norm, norm_pow, hz, one_pow, one_pow]
  have hminus : Complex.normSq (1 - z ^ 2) = 0 := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, zero_add] at hplus hsquare ⊢
    nlinarith
  have hzsq : z ^ 2 = 1 := (sub_eq_zero.mp (Complex.normSq_eq_zero.mp hminus)).symm
  have hw2 : weight ^ 2 = 1 := realize.injective (by simpa only [z, map_pow, map_one] using hzsq)
  exact hfour (by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hw2, one_pow])

private theorem isingWeightTable_square {K : Type*} [Field K] (weight : K)
    (hdenominator : 1 + weight ^ 2 ≠ 0) :
    isingWeightTable weight * isingWeightTable weight =
      fun i j => (1 + weight ^ 2) * isingWeightTable (2 * weight / (1 + weight ^ 2)) i j := by
  have hscale : (1 + weight ^ 2) * (2 * weight / (1 + weight ^ 2)) = weight + weight := by
    rw [mul_comm, div_mul_cancel₀ _ hdenominator, two_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, isingWeightTable, ← pow_two, hscale, add_comm]

private theorem unrestricted_ising_hard {d : ℕ} (P : Presentation d)
    (weight : P.K) (hweight : weight ≠ 0) (hfour : weight ^ 4 ≠ 1) :
    GraphMatrixStructuredSharpPComplete (P.graphDomain 2) (isingWeightTable weight) := by
  by_cases hfinite : IsOfFinOrder weight
  · let : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
    let Q := P.graphDomain 2
    let denominator := 1 + weight ^ 2
    let seriesWeight := 2 * weight / denominator
    let M := isingWeightTable weight
    have hden : denominator ≠ 0 := isingSquareDenominator_ne_zero weight hfour
    have hseries : seriesWeight ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hweight) hden
    have hseriesInfinite : ¬ IsOfFinOrder seriesWeight :=
      isingSeriesWeight_not_finite (SymPlGH.Bridge.presentationComplexEmbedding P)
        weight hfinite hfour
    have hnontorsion := unrestrictedIsingHard_of_distinctPowers P seriesWeight hseries
      (SymPlGH.Problem.pottsScalarPowers_injective seriesWeight hseries hseriesInfinite)
    have hnormal : (fun i j => denominator⁻¹ * (M * M) i j) = isingWeightTable seriesWeight := by
      funext i j
      rw [isingWeightTable_square weight hden]
      change denominator⁻¹ * (denominator * isingWeightTable seriesWeight i j) = _
      exact inv_mul_cancel_left₀ hden _
    have hsquare : GraphMatrixStructuredSharpPComplete Q (M * M) := by
      apply graphMatrixStructuredSharpPComplete_of_scaled Q (M * M) denominator⁻¹
      exact (congrArg (fun table => GraphMatrixStructuredSharpPComplete Q table) hnormal).mpr hnontorsion
    intro problem
    obtain ⟨initial⟩ := hsquare problem
    exact ⟨(seriesSquareExactFiniteQuery Q M).comp initial⟩
  · exact unrestrictedIsingHard_of_distinctPowers P weight hweight
      (SymPlGH.Problem.pottsScalarPowers_injective weight hweight hfinite)

end SymPlGH.Problem.GraphMatrix

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.Statement (Presentation.graphDomain)
open SymPlGH.Problem.GraphMatrix

/-- For arbitrary multigraphs, the fixed zero-field Ising interaction
is #P-hard at every nonzero weight outside the fourth roots of unity.
Both the query and recovery programs are standard polynomial-time TM2s. -/
theorem zero_field_ising_unrestricted_sharp_p_complete (field : ExactFieldPresentation)
    (weight : field.K) (hweight : weight ≠ 0) (hfour : weight ^ 4 ≠ 1) :
    GraphMatrixStructuredSharpPComplete (field.toValueCodecPresentation.graphDomain 2)
      (zeroFieldIsingPresentation field weight).interaction.table :=
  unrestricted_ising_hard field.toValueCodecPresentation weight hweight hfour

end SymPlGH.GHStatement
