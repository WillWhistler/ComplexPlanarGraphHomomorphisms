module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWCubicLoopBridge
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWCubicZeroProductNormalization
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWQuarticZeroProductGadgets
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWFixedBinaryGadgetTransport

/-!
# Literal cubic zero-product replacements

Each physical replacement keeps EQ₃ and pays its single nonzero scalar
through the fixed binary gadget simulator.
-/

@[expose] public section

namespace SymPlGH.Bridge.KowalczykCubic

open SymPlGH.Statement
open KowalczykQuartic (ScaledGenerator Transfer weightedTransfer starter)
open scoped Matrix

variable (P : Presentation 2)

def BooleanCSPCaiFuGWCubicZeroProductGadgets.allowed (label : Bool × ℕ) : Prop := label.1 = false → label.2 = 3
open BooleanCSPCaiFuGWCubicZeroProductGadgets
theorem copy_allowed : allowed (false, 3) := by simp [allowed]
theorem gen_allowed : allowed (true, 0) := by simp [allowed]

theorem s2_symmetric_booleanCSPCaiFuGWCubicZeroProductGadgets (a b : P.K) (i j : Fin 2) :
    (loopBridge P a b).sourceValue ![i,j] = (loopBridge P a b).sourceValue ![j,i] := by
  simp only [loopBridge_value]
  fin_cases i <;> fin_cases j <;>
    simp [weight7, diagonal7, guoWilliamsDiagonal, guoWilliamsGenerator, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

theorem s2_right_coordinates_booleanCSPCaiFuGWCubicZeroProductGadgets (a : P.K) :
    guoWilliamsBoundaryCoordinates (loopBridge P a 0) = ![a + a ^ 4,a ^ 3,a ^ 2] := by
  funext i
  fin_cases i <;> simp [guoWilliamsBoundaryCoordinates, loopBridge_value, weight7, diagonal7,
    guoWilliamsGenerator, guoWilliamsDiagonal, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem s2_left_coordinates_booleanCSPCaiFuGWCubicZeroProductGadgets (b : P.K) :
    guoWilliamsBoundaryCoordinates (loopBridge P 0 b) = ![b ^ 2,b ^ 3,b + b ^ 4] := by
  funext i
  fin_cases i <;> simp [guoWilliamsBoundaryCoordinates, loopBridge_value, weight7, diagonal7,
    guoWilliamsGenerator, guoWilliamsDiagonal, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem m4s1_right_coordinates (a : P.K) :
    guoWilliamsBoundaryCoordinates ((fourthTransfer a 0).orbit 1) = ![2 * a + a ^ 4,1 + a ^ 3,a ^ 2] := by
  rw [Transfer.orbit_coordinates, pow_one]
  change m4 a 0 *ᵥ starter a 0 = _
  funext i
  fin_cases i <;> simp [m4, weightedTransfer, starter, guoWilliamsGenerator, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three] <;> ring

theorem m4s1_left_coordinates (b : P.K) :
    guoWilliamsBoundaryCoordinates ((fourthTransfer 0 b).orbit 1) = ![b ^ 2,1 + b ^ 3,2 * b + b ^ 4] := by
  rw [Transfer.orbit_coordinates, pow_one]
  change m4 0 b *ᵥ starter 0 b = _
  funext i
  fin_cases i <;> simp [m4, weightedTransfer, starter, guoWilliamsGenerator, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three] <;> ring

/-- The scaled generator with coordinates `(s2First a, s2Last a)` for parameters `(a, 0)`. -/
def s2ZeroRight (a : P.K) (nonzero : a ≠ 0) : ScaledGenerator P a 0 (s2First a) (s2Last a) 3 :=
  ScaledGenerator.ofCoordinates P (loopBridge P a 0) (a ^ 3) (pow_ne_zero _ nonzero)
    (s2_symmetric_booleanCSPCaiFuGWCubicZeroProductGadgets P a 0)
    ((s2_right_coordinates_booleanCSPCaiFuGWCubicZeroProductGadgets P a).trans (ScaledGenerator.scaled_coordinates P _ _ _ (pow_ne_zero _ nonzero)))
    (loopBridge_usesLabels P a 0 copy_allowed gen_allowed)

/-- The scaled generator with coordinates `(s2Last b, s2First b)` for parameters `(0, b)`. -/
def s2ZeroLeft (b : P.K) (nonzero : b ≠ 0) : ScaledGenerator P 0 b (s2Last b) (s2First b) 3 :=
  ScaledGenerator.ofCoordinates P (loopBridge P 0 b) (b ^ 3) (pow_ne_zero _ nonzero)
    (s2_symmetric_booleanCSPCaiFuGWCubicZeroProductGadgets P 0 b)
    ((s2_left_coordinates_booleanCSPCaiFuGWCubicZeroProductGadgets P b).trans (ScaledGenerator.scaled_coordinates P _ _ _ (pow_ne_zero _ nonzero)))
    (loopBridge_usesLabels P 0 b copy_allowed gen_allowed)

/-- The scaled generator with coordinates `(m4s1First a, m4s1Last a)` for parameters `(a, 0)` when
    `1 + a³ ≠ 0`. -/
def m4s1ZeroRight (a : P.K) (nonzero : 1 + a ^ 3 ≠ 0) :
    ScaledGenerator P a 0 (m4s1First a) (m4s1Last a) 3 :=
  ScaledGenerator.ofCoordinates P ((fourthTransfer a 0).orbit 1) (1 + a ^ 3) nonzero
    ((fourthTransfer a 0).orbit_symmetric 1)
    ((m4s1_right_coordinates P a).trans (ScaledGenerator.scaled_coordinates P _ _ _ nonzero))
    ((fourthTransfer a 0).orbit_labels copy_allowed gen_allowed 1)

/-- The scaled generator with coordinates `(m4s1Last b, m4s1First b)` for parameters `(0, b)` when
    `1 + b³ ≠ 0`. -/
def m4s1ZeroLeft (b : P.K) (nonzero : 1 + b ^ 3 ≠ 0) :
    ScaledGenerator P 0 b (m4s1Last b) (m4s1First b) 3 :=
  ScaledGenerator.ofCoordinates P ((fourthTransfer 0 b).orbit 1) (1 + b ^ 3) nonzero
    ((fourthTransfer 0 b).orbit_symmetric 1)
    ((m4s1_left_coordinates P b).trans (ScaledGenerator.scaled_coordinates P _ _ _ nonzero))
    ((fourthTransfer 0 b).orbit_labels copy_allowed gen_allowed 1)

theorem power_four (a : P.K) (power : a ^ 3 = -1) : a ^ 4 = -a := by
  rw [pow_succ, power, neg_one_mul]

/-- The scaled generator with coordinates `(2a, 0)` for parameters `(a, 0)` when `a³ = -1`. -/
def m4s2ZeroRight (a : P.K) (power : a ^ 3 = -1) : ScaledGenerator P a 0 (2 * a) 0 3 := by
  let operation := fourthTransfer a (0 : P.K)
  let right := loopBridge P a 0
  refine ScaledGenerator.ofCoordinates P (operation.boundary.applyLastPair right) (-1)
    (neg_ne_zero.mpr one_ne_zero) (operation.action_symmetric right (s2_symmetric_booleanCSPCaiFuGWCubicZeroProductGadgets P a 0)) ?_ ?_
  · rw [operation.action_coordinates right (s2_symmetric_booleanCSPCaiFuGWCubicZeroProductGadgets P a 0), s2_right_coordinates_booleanCSPCaiFuGWCubicZeroProductGadgets]
    change m4 a 0 *ᵥ ![a + a ^ 4,a ^ 3,a ^ 2] = (-1 : P.K) • starter (2 * a) 0
    rw [power_four P a power, power, add_neg_cancel]
    funext i
    fin_cases i <;> simp [m4, weightedTransfer, starter, guoWilliamsGenerator, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, pow_succ]
  · exact PaletteFormalBoundary.usesLabels_applyLastPair (operation.labels copy_allowed gen_allowed)
      (loopBridge_usesLabels P a 0 copy_allowed gen_allowed)

/-- The scaled generator with coordinates `(0, 2b)` for parameters `(0, b)` when `b³ = -1`. -/
def m4s2ZeroLeft (b : P.K) (power : b ^ 3 = -1) : ScaledGenerator P 0 b 0 (2 * b) 3 := by
  let operation := fourthTransfer (0 : P.K) b
  let right := loopBridge P 0 b
  refine ScaledGenerator.ofCoordinates P (operation.boundary.applyLastPair right) (-1)
    (neg_ne_zero.mpr one_ne_zero) (operation.action_symmetric right (s2_symmetric_booleanCSPCaiFuGWCubicZeroProductGadgets P 0 b)) ?_ ?_
  · rw [operation.action_coordinates right (s2_symmetric_booleanCSPCaiFuGWCubicZeroProductGadgets P 0 b), s2_left_coordinates_booleanCSPCaiFuGWCubicZeroProductGadgets]
    change m4 0 b *ᵥ ![b ^ 2,b ^ 3,b + b ^ 4] = (-1 : P.K) • starter 0 (2 * b)
    rw [power_four P b power, power, add_neg_cancel]
    funext i
    fin_cases i <;> simp [m4, weightedTransfer, starter, guoWilliamsGenerator, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, pow_succ]
  · exact PaletteFormalBoundary.usesLabels_applyLastPair (operation.labels copy_allowed gen_allowed)
      (loopBridge_usesLabels P 0 b copy_allowed gen_allowed)

abbrev FixedHard (a b : P.K) := CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard
  (caiFuGWBinarySinglePresentation P (guoWilliamsGenerator a b)) 3

private theorem transfer {a b u v : P.K} (gadget : ScaledGenerator P a b u v 3)
    (hard : FixedHard P u v) : FixedHard P a b :=
  guoWilliamsFixedBinaryHard_of_scaledBoundary P (guoWilliamsGenerator a b) (guoWilliamsGenerator u v)
    3 (Or.inl rfl) gadget.boundary gadget.leftLabels gadget.scale gadget.nonzero gadget.value hard

variable (nonzeroHard : ∀ a b : P.K, HardParameters a b → FixedHard P a b)
include nonzeroHard

private theorem zeroRight_regular (a : P.K) (nonzero : a ≠ 0) (scale : 1 + a ^ 3 ≠ 0) :
    FixedHard P a 0 := by
  let : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  rcases zeroRight_some_normalized a nonzero scale with first | second
  · exact transfer P (s2ZeroRight P a nonzero) (nonzeroHard _ _ first)
  · exact transfer P (m4s1ZeroRight P a scale) (nonzeroHard _ _ second)

private theorem zeroLeft_regular (b : P.K) (nonzero : b ≠ 0) (scale : 1 + b ^ 3 ≠ 0) :
    FixedHard P 0 b := by
  let : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  rcases zeroRight_some_normalized b nonzero scale with first | second
  · exact transfer P (s2ZeroLeft P b nonzero) (nonzeroHard _ _ first.swap)
  · exact transfer P (m4s1ZeroLeft P b scale) (nonzeroHard _ _ second.swap)

/-- The cubic problem with parameters `a ≠ 0` and `0` is hard. -/
theorem zeroRight_hard (a : P.K) (nonzero : a ≠ 0) : FixedHard P a 0 := by
  let : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  by_cases scale : 1 + a ^ 3 = 0
  · have power : a ^ 3 = -1 := by linear_combination scale
    exact transfer P (m4s2ZeroRight P a power) (zeroRight_regular P nonzeroHard (2 * a)
      (mul_ne_zero (by norm_num) nonzero) (zeroRight_rescaled_cube a power))
  · exact zeroRight_regular P nonzeroHard a nonzero scale

/-- The cubic problem with parameters `0` and `b ≠ 0` is hard. -/
theorem zeroLeft_hard (b : P.K) (nonzero : b ≠ 0) : FixedHard P 0 b := by
  let : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  by_cases scale : 1 + b ^ 3 = 0
  · have power : b ^ 3 = -1 := by linear_combination scale
    exact transfer P (m4s2ZeroLeft P b power) (zeroLeft_regular P nonzeroHard (2 * b)
      (mul_ne_zero (by norm_num) nonzero) (zeroRight_rescaled_cube b power))
  · exact zeroLeft_regular P nonzeroHard b nonzero scale

end SymPlGH.Bridge.KowalczykCubic
