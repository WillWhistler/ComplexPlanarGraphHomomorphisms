module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWRealQuarticHardness
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWZeroProductM13Hardness
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWQuarticZeroProductGadgets
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWFixedBinaryGadgetTransport

/-!
# The complete degree-four binary hardness direction

The standard encoding uses only physical EQ₄ vertices. Zero-product
normalization and the general scaling of a Hamming-layer table use
the same paid fixed-degree gadget compiler.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

namespace KowalczykQuartic

variable (P : Presentation 2)

private theorem nonzero_hard (a b : P.K) (h : HardParameters a b) :
    CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard
      (caiFuGWBinarySinglePresentation P (guoWilliamsGenerator a b)) 4 := by
  by_cases realProduct : (presentationComplexEmbedding P (a * b)).im = 0
  · by_cases realSum : (presentationComplexEmbedding P (a ^ 4 + b ^ 4)).im = 0
    · exact guoWilliamsFourReal_fixedDegreeHard_of_product_ne_zero P a b
        h.nonzeroProduct h.nonRankOne h.differentPowers h.negativeException realProduct realSum
    · exact guoWilliamsFourNonreal_fixedDegreeHard_of_product_ne_one P a b h.nonRankOne h.differentPowers
        (Or.inr (by simpa [kowalczykDegreeFourY] using realSum))
  · exact guoWilliamsFourNonreal_fixedDegreeHard_of_product_ne_one P a b h.nonRankOne h.differentPowers
      (Or.inl (by simpa [kowalczykDegreeFourX] using realProduct))

/-- A scaled generator gadget for `a, b` built from `u, v` transfers encoded hardness of the
    degree-four model from the generator of `u, v` to the generator of `a, b`. -/
theorem ScaledGenerator.fixed_degree_hard {a b u v : P.K} (gadget : ScaledGenerator P a b u v)
    (hard : CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard
      (caiFuGWBinarySinglePresentation P (guoWilliamsGenerator u v)) 4) :
    CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard
      (caiFuGWBinarySinglePresentation P (guoWilliamsGenerator a b)) 4 :=
  guoWilliamsFixedBinaryHard_of_scaledBoundary P (guoWilliamsGenerator a b) (guoWilliamsGenerator u v)
    4 (Or.inr rfl) gadget.boundary gadget.leftLabels gadget.scale gadget.nonzero (gadget.value) hard

private theorem zeroRight_regular (a : P.K) (nonzero : a ≠ 0) (scale : 1 + a ^ 4 ≠ 0) :
    CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard
      (caiFuGWBinarySinglePresentation P (guoWilliamsGenerator a 0)) 4 := by
  let : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  rcases zeroRight_some_normalized a nonzero scale with first | second
  · exact (s2ZeroRight P a nonzero).fixed_degree_hard P (nonzero_hard P _ _ first)
  · exact (m1s1ZeroRight P a scale).fixed_degree_hard P (nonzero_hard P _ _ second)

private theorem zeroLeft_regular (b : P.K) (nonzero : b ≠ 0) (scale : 1 + b ^ 4 ≠ 0) :
    CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard
      (caiFuGWBinarySinglePresentation P (guoWilliamsGenerator 0 b)) 4 := by
  let : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  rcases zeroRight_some_normalized b nonzero scale with first | second
  · exact (s2ZeroLeft P b nonzero).fixed_degree_hard P (nonzero_hard P _ _ first.swap)
  · exact (m1s1ZeroLeft P b scale).fixed_degree_hard P (nonzero_hard P _ _ second.swap)

/-- The quartic model with parameters `a ≠ 0` and `0` is encoded hard. -/
theorem zeroRight_hard (a : P.K) (nonzero : a ≠ 0) :
    CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard
      (caiFuGWBinarySinglePresentation P (guoWilliamsGenerator a 0)) 4 := by
  let : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  by_cases scale : 1 + a ^ 4 = 0
  · have power : a ^ 4 = -1 := by linear_combination scale
    exact (m1s2ZeroRight P a power).fixed_degree_hard P (zeroRight_regular P (2 * a)
      (mul_ne_zero (by norm_num) nonzero) (zeroRight_rescaled_fourth_power a power).2)
  · exact zeroRight_regular P a nonzero scale

/-- The quartic model with parameters `0` and `b ≠ 0` is encoded hard. -/
theorem zeroLeft_hard (b : P.K) (nonzero : b ≠ 0) :
    CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard
      (caiFuGWBinarySinglePresentation P (guoWilliamsGenerator 0 b)) 4 := by
  let : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  by_cases scale : 1 + b ^ 4 = 0
  · have power : b ^ 4 = -1 := by linear_combination scale
    exact (m1s2ZeroLeft P b power).fixed_degree_hard P (zeroLeft_regular P (2 * b)
      (mul_ne_zero (by norm_num) nonzero) (zeroRight_rescaled_fourth_power b power).2)
  · exact zeroLeft_regular P b nonzero scale

end KowalczykQuartic

/-- Hardness for every normalized binary parameter outside the
quartic planar easy equations. -/
theorem guoWilliamsFourNormalized_fixedDegreeHard (P : Presentation 2) (a b : P.K)
    (nonRankOne : a * b ≠ 1) (differentPowers : a ^ 4 ≠ b ^ 4)
    (negativeException : ¬ (a * b = -1 ∧ a ^ 4 + b ^ 4 = 0)) :
    CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard
      (caiFuGWBinarySinglePresentation P (guoWilliamsGenerator a b)) 4 := by
  by_cases zero : a * b = 0
  · rcases mul_eq_zero.mp zero with left | right
    · subst a
      exact KowalczykQuartic.zeroLeft_hard P b (by
        intro hb
        subst b
        exact differentPowers rfl)
    · subst b
      exact KowalczykQuartic.zeroRight_hard P a (by
        intro ha
        subst a
        exact differentPowers rfl)
  · exact KowalczykQuartic.nonzero_hard P a b ⟨zero, nonRankOne, differentPowers, negativeException⟩

/-- The degree-four entry required by the encoded Guo–Williams hard
seed. This statement accepts the original unscaled table `[x,y,z]`. -/
theorem guoWilliamsFour_fixedDegreeHard (P : Presentation 2) (x y z : P.K)
    (outside : ¬ GuoWilliamsFixedDegreePlanarEasyEquations 4 x y z) :
    CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard
      (caiFuGWBinarySinglePresentation P (caiFuSymmetricBinaryMatrix x y z)) 4 := by
  have hy : y ≠ 0 := fun zero => outside (Or.inr (Or.inl zero))
  let a := x / y
  let b := z / y
  have first : y * a = x := by dsimp only [a]; field_simp [hy]
  have last : y * b = z := by dsimp only [b]; field_simp [hy]
  have scaleProduct : x * z = y ^ 2 * (a * b) := by
    rw [← first, ← last]
    ring
  have nonRankOne : a * b ≠ 1 := by
    intro equal
    exact outside (Or.inl (by simpa only [equal, mul_one] using scaleProduct))
  have different : a ^ 4 ≠ b ^ 4 := by
    intro equal
    apply outside
    right; right; right
    rw [← first, ← last, mul_pow, mul_pow, equal]
  have negativeException : ¬ (a * b = -1 ∧ a ^ 4 + b ^ 4 = 0) := by
    intro ⟨product, sum⟩
    have b4 : b ^ 4 = -(a ^ 4) := by linear_combination sum
    have fourthProduct : a ^ 4 * b ^ 4 = 1 := by rw [← mul_pow, product]; norm_num
    have a8 : a ^ 8 = -1 := by rw [b4] at fourthProduct; linear_combination -fourthProduct
    have a16 : a ^ 16 = 1 := by
      calc
        _ = (a ^ 8) ^ 2 := by ring
        _ = _ := by rw [a8]; norm_num
    have anti : x * z = -(y ^ 2) := by rw [scaleProduct, product, mul_neg_one]
    have equal : x ^ (4 * 4) = y ^ (4 * 4) := by
      change x ^ 16 = y ^ 16
      rw [← first, mul_pow, a16, mul_one]
    exact outside (Or.inr (Or.inr (Or.inl ⟨anti, equal⟩)))
  exact guoWilliamsFixedBinaryHard_of_normalized P x y z 4 (Or.inr rfl) hy
    (guoWilliamsFourNormalized_fixedDegreeHard P a b nonRankOne different negativeException)

end SymPlGH.Bridge
