module

public import SymPlGH.Problem.Balanced.BalancedClassCensus
public import SymPlGH.Problem.Balanced.BalancedCubeSaturation
public import SymPlGH.Core.Matrix.MatrixSumsOfProjections

/-!
# The two support families of the balanced cube

The source and range projections have the same sum. The real
stochastic coordinates bound this sum by the identity. Hence
the individual projections in each family are orthogonal,
and every correlation is supported on the sum on both sides.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH
open scoped Classical Matrix MatrixOrder Matrix.Norms.L2Operator BigOperators ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The balanced correlation divided by the size of the mask. -/
def balancedPartialMap (H : Matrix I I ℂ) (S : Finset I) (a b : I) : Matrix I I ℂ :=
  (S.card : ℂ)⁻¹ • maskedCorrelation H S a b

private theorem balancedPartialMap_rangeSum (H : Matrix I I ℂ) (hadamard : H.IsHadamard)
    (S : Finset I) (a : I) : (∑ b, balancedPartialMap H S a b * (balancedPartialMap H S a b)ᴴ) =
      balancedClassMean H S := by
  simp only [balancedPartialMap,Matrix.conjTranspose_smul,star_inv₀,star_natCast,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,← pow_two,← Finset.smul_sum]
  rw [sum_maskedCorrelation_rangeGram H hadamard]
  rfl

private theorem balancedPartialMap_sourceSum (H : Matrix I I ℂ) (hadamard : H.IsHadamard)
    (S : Finset I) (a : I) : (∑ b, (balancedPartialMap H S a b)ᴴ * balancedPartialMap H S a b) =
      balancedClassMean H S := by
  simp only [balancedPartialMap,Matrix.conjTranspose_smul,star_inv₀,star_natCast,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,← pow_two,← Finset.smul_sum]
  rw [sum_maskedCorrelation_sourceGram H hadamard]
  rfl

/-- The two projection families have the class mean as their
common sum and inherit its support on either side. -/
structure BalancedClassSupport (H : Matrix I I ℂ) (S : Finset I) : Prop where
  projection : IsStarProjection (balancedClassMean H S)
  rangeSum : ∀ a, (∑ b, balancedPartialMap H S a b * (balancedPartialMap H S a b)ᴴ) = balancedClassMean H S
  sourceSum : ∀ a, (∑ b, (balancedPartialMap H S a b)ᴴ * balancedPartialMap H S a b) = balancedClassMean H S
  rangeOrthogonal : ∀ a, Pairwise fun b c =>
    (balancedPartialMap H S a b * (balancedPartialMap H S a b)ᴴ) *
      (balancedPartialMap H S a c * (balancedPartialMap H S a c)ᴴ) = 0
  sourceOrthogonal : ∀ a, Pairwise fun b c =>
    ((balancedPartialMap H S a b)ᴴ * balancedPartialMap H S a b) *
      ((balancedPartialMap H S a c)ᴴ * balancedPartialMap H S a c) = 0
  rangeProjection : ∀ a b,
    IsStarProjection (balancedPartialMap H S a b * (balancedPartialMap H S a b)ᴴ)
  sourceProjection : ∀ a b,
    IsStarProjection ((balancedPartialMap H S a b)ᴴ * balancedPartialMap H S a b)
  supported : ∀ a b, balancedClassMean H S * balancedPartialMap H S a b * balancedClassMean H S =
    balancedPartialMap H S a b

/-- Annulus stationarity forces an ordinary class projection
with both sets of balanced partial isometries on its range. -/
theorem balancedClassSupport_of_stationarity (H : Matrix I I ℂ) (hadamard : H.IsHadamard)
    (S : Finset I) (nonempty : S.Nonempty)
    (stationary : maskedAnnulusGram H S *ᵥ alternatingFourStar H =
      ((Fintype.card I : ℂ)^5 * (S.card : ℂ)^3) • alternatingFourStar H) :
    BalancedClassSupport H S := by
  let L := balancedPartialMap H S
  let E (a b : I) := L a b * (L a b)ᴴ
  let F (a b : I) := (L a b)ᴴ * L a b
  let P := balancedClassMean H S
  obtain ⟨ref,_⟩ := nonempty
  have sandwich (a b : I) : L a b * (L a b)ᴴ * L a b = L a b :=
    maskedCorrelation_scaled_partialIsometry H hadamard S ⟨ref,‹ref ∈ S›⟩ stationary a b
  have ranProj (a b : I) : IsStarProjection (E a b) := by
    refine isStarProjection_iff'.mpr ⟨?_,?_⟩
    · change (L a b * (L a b)ᴴ) * (L a b * (L a b)ᴴ) = L a b * (L a b)ᴴ
      rw [← Matrix.mul_assoc,sandwich]
    · simp [E,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_mul]
  have srcProj (a b : I) : IsStarProjection (F a b) := by
    refine isStarProjection_iff'.mpr ⟨?_,?_⟩
    · change ((L a b)ᴴ * L a b) * ((L a b)ᴴ * L a b) = _
      rw [Matrix.mul_assoc,← Matrix.mul_assoc (L a b) (L a b)ᴴ,sandwich]
    · simp [F,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_mul]
  have ranSum (a : I) : ∑ b, E a b = P := balancedPartialMap_rangeSum H hadamard S a
  have srcSum (a : I) : ∑ b, F a b = P := balancedPartialMap_sourceSum H hadamard S a
  have positive : 0 ≤ P := (ranSum ref) ▸ Finset.sum_nonneg (fun b _ => (ranProj ref b).nonneg)
  have within : P ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg P positive).mp
      (balancedClassMean_norm_le_one H hadamard S ⟨ref,‹ref ∈ S›⟩)
  have ran (a : I) := sum_isStarProjection_of_le_one (E a) (ranProj a) ((ranSum a).symm ▸ within)
  have src (a : I) := sum_isStarProjection_of_le_one (F a) (srcProj a) ((srcSum a).symm ▸ within)
  have proj : IsStarProjection P := ranSum ref ▸ (ran ref).2
  refine ⟨proj,ranSum,srcSum,fun a => (ran a).1,fun a => (src a).1,ranProj,srcProj,?_⟩
  intro a b
  have liveE : E a b ≤ P := (ranSum a) ▸ Finset.single_le_sum (fun j _ => (ranProj a j).nonneg) (Finset.mem_univ b)
  have liveF : F a b ≤ P := (srcSum a) ▸ Finset.single_le_sum (fun j _ => (srcProj a j).nonneg) (Finset.mem_univ b)
  have left : P * L a b = L a b := by
    calc
      _ = P * (E a b * L a b) := congrArg (P * ·) (sandwich a b).symm
      _ = E a b * L a b := by
        rw [← Matrix.mul_assoc,(proj.mul_right_and_mul_left_of_nonneg_of_le (ranProj a b).nonneg liveE).2]
      _ = _ := sandwich a b
  have right : L a b * P = L a b := by
    have restrict : L a b * F a b = L a b := by
      change L a b * ((L a b)ᴴ * L a b) = _
      rw [← Matrix.mul_assoc,sandwich]
    calc
      _ = (L a b * F a b) * P := congrArg (· * P) restrict.symm
      _ = L a b * F a b := by
        rw [Matrix.mul_assoc,(proj.mul_right_and_mul_left_of_nonneg_of_le (srcProj a b).nonneg liveF).1]
      _ = _ := restrict
  change P * L a b * P = L a b
  rw [left,right]

end SymPlGH.TwoSorted
