module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWQuarticPhysicalOrbit
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWQuarticZeroProductNormalization

/-!
# Literal scaled right generators for zero product

The S₂ path, one M₁ step, and their composition use the same ordered
boundary constructors as the three-coordinate quartic orbit.
-/

@[expose] public section

namespace SymPlGH.Bridge.KowalczykQuartic

open SymPlGH.Statement
open scoped Matrix

variable (P : Presentation 2)

/-- A fixed physical right replacement with its exact scalar and label law. -/
structure ScaledGenerator (a b u v : P.K) (degree : ℕ := 4) where
  boundary : RightBoundary a b
  scale : P.K
  nonzero : scale ≠ 0
  value : ∀ p : Fin 2 → Fin 2, boundary.sourceValue p = scale * guoWilliamsGenerator u v (p 0) (p 1)
  leftLabels : boundary.UsesLabels (fun label => label.1 = false → label.2 = degree)

theorem quarter_generator_label : (true, (0 : ℕ)).1 = false → (true, (0 : ℕ)).2 = 4 := by simp
theorem quarter_copy_label : (false, (4 : ℕ)).1 = false → (false, (4 : ℕ)).2 = 4 := by simp

/-- A scaled generator from a symmetric right boundary and a nonzero scale. -/
def ScaledGenerator.ofCoordinates {a b u v : P.K} {degree : ℕ}
    (right : RightBoundary a b) (s : P.K) (nonzero : s ≠ 0)
    (symm : ∀ i j : Fin 2, right.sourceValue ![i,j] = right.sourceValue ![j,i])
    (coordinates : guoWilliamsBoundaryCoordinates right = s • starter u v)
    (labels : right.UsesLabels (fun label => label.1 = false → label.2 = degree)) :
    ScaledGenerator P a b u v degree where
  boundary := right
  scale := s
  nonzero := nonzero
  leftLabels := labels
  value := by
    intro p
    have ordered : (![p 0,p 1] : Fin 2 → Fin 2) = p := by
      funext i
      fin_cases i <;> rfl
    rw [← ordered]
    change right.sourceValue ![p 0,p 1] = s * guoWilliamsGenerator u v (p 0) (p 1)
    generalize p 0 = i
    generalize p 1 = j
    have first := congrFun coordinates (0 : Fin 3)
    have middle := congrFun coordinates (1 : Fin 3)
    have last := congrFun coordinates (2 : Fin 3)
    fin_cases i <;> fin_cases j
    · simpa [guoWilliamsBoundaryCoordinates, starter, guoWilliamsGenerator] using first
    · simpa [guoWilliamsBoundaryCoordinates, starter, guoWilliamsGenerator] using middle
    · change right.sourceValue ![1,0] = s * guoWilliamsGenerator u v 1 0
      exact (symm 1 0).trans (by
        simpa [guoWilliamsBoundaryCoordinates, starter, guoWilliamsGenerator] using middle)
    · simpa [guoWilliamsBoundaryCoordinates, starter, guoWilliamsGenerator] using last

theorem BooleanCSPCaiFuGWQuarticZeroProductGadgets.s2_symmetric (a b : P.K) (i j : Fin 2) :
    (wrappedM22 P a b).sourceValue ![i,j] = (wrappedM22 P a b).sourceValue ![j,i] := by
  simp only [wrappedM22_value, wrappedM22Table_symm]
open BooleanCSPCaiFuGWQuarticZeroProductGadgets

theorem BooleanCSPCaiFuGWQuarticZeroProductGadgets.s2_right_coordinates (a : P.K) :
    guoWilliamsBoundaryCoordinates (wrappedM22 P a 0) = ![a + a ^ 5,a ^ 4,a ^ 3] := by
  funext i
  fin_cases i <;> simp [guoWilliamsBoundaryCoordinates, wrappedM22_value, wrappedM22Table,
    guoWilliamsGenerator, guoWilliamsDiagonal, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem BooleanCSPCaiFuGWQuarticZeroProductGadgets.s2_left_coordinates (b : P.K) :
    guoWilliamsBoundaryCoordinates (wrappedM22 P 0 b) = ![b ^ 3,b ^ 4,b + b ^ 5] := by
  funext i
  fin_cases i <;> simp [guoWilliamsBoundaryCoordinates, wrappedM22_value, wrappedM22Table,
    guoWilliamsGenerator, guoWilliamsDiagonal, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem m1s1_right_coordinates (a : P.K) :
    guoWilliamsBoundaryCoordinates ((firstTransfer a 0).orbit 1) = ![2 * a + a ^ 5,1 + a ^ 4,a ^ 3] := by
  rw [Transfer.orbit_coordinates, pow_one]
  change m1 a 0 *ᵥ starter a 0 = _
  funext i
  fin_cases i <;> simp [m1, weightedTransfer, doubledWeight, starter, guoWilliamsGenerator,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem m1s1_left_coordinates (b : P.K) :
    guoWilliamsBoundaryCoordinates ((firstTransfer 0 b).orbit 1) = ![b ^ 3,1 + b ^ 4,2 * b + b ^ 5] := by
  rw [Transfer.orbit_coordinates, pow_one]
  change m1 0 b *ᵥ starter 0 b = _
  funext i
  fin_cases i <;> simp [m1, weightedTransfer, doubledWeight, starter, guoWilliamsGenerator,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- For `scale ≠ 0`, the vector `(first, scale, last)` is `scale` times the starter vector at
    `(first / scale, last / scale)`. -/
theorem ScaledGenerator.scaled_coordinates (first scale last : P.K) (nonzero : scale ≠ 0) :
    ![first,scale,last] = scale • starter (first / scale) (last / scale) := by
  funext i
  fin_cases i <;> simp [starter, Pi.smul_apply, smul_eq_mul] <;> field_simp [nonzero]

/-- The scaled generator with coordinates `(s2First a, s2Last a)` for parameters `(a, 0)`. -/
def s2ZeroRight (a : P.K) (nonzero : a ≠ 0) :
    ScaledGenerator P a 0 (s2First a) (s2Last a) :=
  ScaledGenerator.ofCoordinates P (wrappedM22 P a 0) (a ^ 4) (pow_ne_zero _ nonzero) (s2_symmetric P a 0)
    ((s2_right_coordinates P a).trans (ScaledGenerator.scaled_coordinates P _ _ _ (pow_ne_zero _ nonzero)))
    (wrappedM22_usesLabels P a 0 quarter_copy_label quarter_generator_label)

/-- The scaled generator with coordinates `(s2Last b, s2First b)` for parameters `(0, b)`. -/
def s2ZeroLeft (b : P.K) (nonzero : b ≠ 0) :
    ScaledGenerator P 0 b (s2Last b) (s2First b) :=
  ScaledGenerator.ofCoordinates P (wrappedM22 P 0 b) (b ^ 4) (pow_ne_zero _ nonzero) (s2_symmetric P 0 b)
    ((s2_left_coordinates P b).trans (ScaledGenerator.scaled_coordinates P _ _ _ (pow_ne_zero _ nonzero)))
    (wrappedM22_usesLabels P 0 b quarter_copy_label quarter_generator_label)

/-- The scaled generator with coordinates `(m1s1First a, m1s1Last a)` for parameters `(a, 0)` when
    `1 + a⁴ ≠ 0`. -/
def m1s1ZeroRight (a : P.K) (nonzero : 1 + a ^ 4 ≠ 0) :
    ScaledGenerator P a 0 (m1s1First a) (m1s1Last a) :=
  ScaledGenerator.ofCoordinates P ((firstTransfer a 0).orbit 1) (1 + a ^ 4) nonzero
    ((firstTransfer a 0).orbit_symmetric 1)
    ((m1s1_right_coordinates P a).trans (ScaledGenerator.scaled_coordinates P _ _ _ nonzero))
    ((firstTransfer a 0).orbit_labels quarter_copy_label quarter_generator_label 1)

/-- The scaled generator with coordinates `(m1s1Last b, m1s1First b)` for parameters `(0, b)` when
    `1 + b⁴ ≠ 0`. -/
def m1s1ZeroLeft (b : P.K) (nonzero : 1 + b ^ 4 ≠ 0) :
    ScaledGenerator P 0 b (m1s1Last b) (m1s1First b) :=
  ScaledGenerator.ofCoordinates P ((firstTransfer 0 b).orbit 1) (1 + b ^ 4) nonzero
    ((firstTransfer 0 b).orbit_symmetric 1)
    ((m1s1_left_coordinates P b).trans (ScaledGenerator.scaled_coordinates P _ _ _ nonzero))
    ((firstTransfer 0 b).orbit_labels quarter_copy_label quarter_generator_label 1)

theorem power_five (a : P.K) (power : a ^ 4 = -1) : a ^ 5 = -a := by
  rw [pow_succ, power, neg_one_mul]

/-- The scaled generator with coordinates `(2a, 0)` for parameters `(a, 0)` when `a⁴ = -1`. -/
def m1s2ZeroRight (a : P.K) (power : a ^ 4 = -1) : ScaledGenerator P a 0 (2 * a) 0 := by
  let operation := firstTransfer a (0 : P.K)
  let right := wrappedM22 P a 0
  refine ScaledGenerator.ofCoordinates P (operation.boundary.applyLastPair right) (-1) (neg_ne_zero.mpr one_ne_zero)
    (operation.action_symmetric right (s2_symmetric P a 0)) ?_ ?_
  · rw [operation.action_coordinates right (s2_symmetric P a 0), s2_right_coordinates]
    change m1 a 0 *ᵥ ![a + a ^ 5,a ^ 4,a ^ 3] = (-1 : P.K) • starter (2 * a) 0
    rw [power_five P a power, power, add_neg_cancel]
    funext i
    fin_cases i <;> simp [m1, weightedTransfer, doubledWeight, starter, guoWilliamsGenerator,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
  · exact PaletteFormalBoundary.usesLabels_applyLastPair
      (operation.labels quarter_copy_label quarter_generator_label)
      (wrappedM22_usesLabels P a 0 quarter_copy_label quarter_generator_label)

/-- The scaled generator with coordinates `(0, 2b)` for parameters `(0, b)` when `b⁴ = -1`. -/
def m1s2ZeroLeft (b : P.K) (power : b ^ 4 = -1) : ScaledGenerator P 0 b 0 (2 * b) := by
  let operation := firstTransfer (0 : P.K) b
  let right := wrappedM22 P 0 b
  refine ScaledGenerator.ofCoordinates P (operation.boundary.applyLastPair right) (-1) (neg_ne_zero.mpr one_ne_zero)
    (operation.action_symmetric right (s2_symmetric P 0 b)) ?_ ?_
  · rw [operation.action_coordinates right (s2_symmetric P 0 b), s2_left_coordinates]
    change m1 0 b *ᵥ ![b ^ 3,b ^ 4,b + b ^ 5] = (-1 : P.K) • starter 0 (2 * b)
    rw [power_five P b power, power, add_neg_cancel]
    funext i
    fin_cases i <;> simp [m1, weightedTransfer, doubledWeight, starter, guoWilliamsGenerator,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
  · exact PaletteFormalBoundary.usesLabels_applyLastPair
      (operation.labels quarter_copy_label quarter_generator_label)
      (wrappedM22_usesLabels P 0 b quarter_copy_label quarter_generator_label)

end SymPlGH.Bridge.KowalczykQuartic
