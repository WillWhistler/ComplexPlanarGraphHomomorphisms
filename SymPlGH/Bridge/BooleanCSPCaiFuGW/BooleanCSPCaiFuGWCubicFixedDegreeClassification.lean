module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWRealCubicInterpolation
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWCubicNonrealInterpolation
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWCubicZeroProductGadgets
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWThreeFixedDegreeHardness
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWQuarticFixedDegreeClassification

/-!
# The complete degree-three binary hardness direction

The real and nonreal interpolation families feed the same paid
cover reduction. All oracle inputs have exact EQ₃, including those
produced by the zero-product and unscaled table substitutions.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

namespace KowalczykCubic

variable (P : Presentation 2)

private theorem outside_negative_exception (a b : P.K) (params : HardParameters a b) :
    ¬ (a * b = -1 ∧ a ^ 3 + b ^ 3 = 0) := by
  intro ⟨product, sum⟩
  have cubeB : b ^ 3 = -(a ^ 3) := by linear_combination sum
  have cubeProduct : a ^ 3 * b ^ 3 = -1 := by rw [← mul_pow, product]; norm_num
  rw [cubeB] at cubeProduct
  have sixth : a ^ 6 = 1 := by linear_combination -cubeProduct
  have twelfth : a ^ 12 = 1 := by
    calc
      a ^ 12 = (a ^ 6) ^ 2 := by ring
      _ = 1 := by rw [sixth, one_pow]
  exact params.outsideAnti ⟨product, twelfth⟩

private theorem nonzeroHard (a b : P.K) (params : HardParameters a b) :
    CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard
      (caiFuGWBinarySinglePresentation P (guoWilliamsGenerator a b)) 3 := by
  have interpolation : Nonempty (GuoWilliamsDegreeThreeDiagonalInterpolation P a b) := by
    let e := presentationComplexEmbedding P
    by_cases product : (e (a * b)).im = 0
    · by_cases sum : (e (a ^ 3 + b ^ 3)).im = 0
      · obtain ⟨query, labels⟩ := exists_realPaidDiagonals P a b params.nonzeroProduct
          params.nonRankOne params.differentPowers (outside_negative_exception P a b params) product sum
        exact ⟨⟨query, labels⟩⟩
      · apply exists_nonrealPaidDiagonals P a b params
        right
        simpa only [map_add, map_pow] using sum
    · apply exists_nonrealPaidDiagonals P a b params
      left
      simpa only [map_mul] using product
  obtain ⟨query⟩ := interpolation
  by_cases negative : a * b = -1
  · exact guoWilliamsNegativeOneThree_fixedDegreeHard_of_diagonalInterpolation P a b negative query
  · exact guoWilliamsRegularThree_fixedDegreeHard_of_diagonalInterpolation P a b
      (left_ne_zero_of_mul params.nonzeroProduct) (right_ne_zero_of_mul params.nonzeroProduct)
      params.nonRankOne negative query

end KowalczykCubic

/-- Hardness for every normalized binary table outside the cubic
planar easy equations. -/
theorem guoWilliamsThreeNormalized_fixedDegreeHard (P : Presentation 2) (a b : P.K)
    (nonRankOne : a * b ≠ 1) (different : a ^ 3 ≠ b ^ 3)
    (outsideAnti : ¬ (a * b = -1 ∧ a ^ 12 = 1)) :
    CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard
      (caiFuGWBinarySinglePresentation P (guoWilliamsGenerator a b)) 3 := by
  by_cases zero : a * b = 0
  · rcases mul_eq_zero.mp zero with left | right
    · subst a
      exact KowalczykCubic.zeroLeft_hard P (KowalczykCubic.nonzeroHard P) b (by
        intro value
        subst b
        exact different rfl)
    · subst b
      exact KowalczykCubic.zeroRight_hard P (KowalczykCubic.nonzeroHard P) a (by
        intro value
        subst a
        exact different rfl)
  · exact KowalczykCubic.nonzeroHard P a b ⟨zero, nonRankOne, different, outsideAnti⟩

/-- The exact degree-three query on the original unscaled table
required by the Guo–Williams hard seed. -/
theorem guoWilliamsThree_fixedDegreeHard (P : Presentation 2) (x y z : P.K)
    (outside : ¬ GuoWilliamsFixedDegreePlanarEasyEquations 3 x y z) :
    CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard
      (caiFuGWBinarySinglePresentation P (caiFuSymmetricBinaryMatrix x y z)) 3 := by
  have hy : y ≠ 0 := fun zero => outside (Or.inr (Or.inl zero))
  let a := x / y
  let b := z / y
  have scaleA : y * a = x := by dsimp only [a]; field_simp [hy]
  have scaleB : y * b = z := by dsimp only [b]; field_simp [hy]
  have scaleProduct : x * z = y ^ 2 * (a * b) := by rw [← scaleA, ← scaleB]; ring
  have nonRankOne : a * b ≠ 1 := by
    intro rankOne
    exact outside (Or.inl (by simpa only [rankOne, mul_one] using scaleProduct))
  have different : a ^ 3 ≠ b ^ 3 := by
    intro same
    apply outside
    right; right; right
    rw [← scaleA, ← scaleB, mul_pow, mul_pow, same]
  have outsideAnti : ¬ (a * b = -1 ∧ a ^ 12 = 1) := by
    intro ⟨product, power⟩
    have anti : x * z = -(y ^ 2) := by rw [scaleProduct, product, mul_neg_one]
    have same : x ^ (4 * 3) = y ^ (4 * 3) := by
      change x ^ 12 = y ^ 12
      rw [← scaleA, mul_pow, power, mul_one]
    exact outside (Or.inr (Or.inr (Or.inl ⟨anti, same⟩)))
  exact guoWilliamsFixedBinaryHard_of_normalized P x y z 3 (Or.inl rfl) hy
    (guoWilliamsThreeNormalized_fixedDegreeHard P a b nonRankOne different outsideAnti)

/-- Every presentation has the hard seed for binary plane problems of degrees three and four. -/
theorem guo_williams_binary_plane_degree34_hard_seed (P : Presentation 2) :
    CaiFuGWBinaryPlaneDegree34HardSeed P :=
  CaiFuGWBinaryPlaneDegree34HardSeed.of_fixedDegrees P
    (guoWilliamsThree_fixedDegreeHard P) (guoWilliamsFour_fixedDegreeHard P)

end SymPlGH.Bridge
