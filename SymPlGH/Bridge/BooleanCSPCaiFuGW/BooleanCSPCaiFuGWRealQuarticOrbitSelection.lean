module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWQuarticOrbitMatrices
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWQuarticOrbitCertificate
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWRealCubicSpectrum

/-!
# Real quartic orbit selection over the original exact field

The checked polynomial alternatives select a nonsingular transition
and a cyclic starter with no positive scalar matrix power.
-/

@[expose] public section

namespace SymPlGH.Bridge.KowalczykQuartic

open scoped Matrix

variable {K : Type} [Field K]

/-- A fixed nonsingular transition and a cyclic starter with a
projectively separated orbit. -/
structure OrbitConditions (transition : Matrix (Fin 3) (Fin 3) K) (initial : Fin 3 → K) : Prop where
  unit : IsUnit transition
  cyclic : IsUnit (guoWilliamsCyclicOrbitColumns transition initial)
  noScalar : ∀ i : ℕ, 0 < i → ∀ scalar : K,
    transition ^ i ≠ scalar • (1 : Matrix (Fin 3) (Fin 3) K)

private theorem mapped_coefficients (embed : K →+* ℂ) (M : Matrix (Fin 3) (Fin 3) K) :
    (embed.mapMatrix M).charpoly.coeff 2 = embed (guoWilliamsCubicQuadraticCoefficient M) ∧
      (embed.mapMatrix M).charpoly.coeff 1 = embed (guoWilliamsCubicLinearCoefficient M) ∧
      (embed.mapMatrix M).charpoly.coeff 0 = embed (guoWilliamsCubicConstantCoefficient M) := by
  obtain ⟨quadratic, linear, constant⟩ := guoWilliamsCubicCharpoly_coefficients (embed.mapMatrix M)
  refine ⟨quadratic.trans ?_, linear.trans ?_, constant.trans ?_⟩
  · simp [guoWilliamsCubicQuadraticCoefficient, RingHom.mapMatrix_apply]
  · simp [guoWilliamsCubicLinearCoefficient, RingHom.mapMatrix_apply]
  · unfold guoWilliamsCubicConstantCoefficient
    rw [map_neg, embed.map_det]

/-- If the cubic coefficients of `M` are `B`, `(X - 1) C`, `(X - 1)³ D` with real `X, B, C, D`, `X
    ≠ 1`, `D ≠ 0`, `C³ ≠ B³ D`, and the cyclic orbit columns have nonzero determinant, then the
    orbit conditions hold. -/
theorem orbit_of_scaledCoefficients (embed : K →+* ℂ)
    (M : Matrix (Fin 3) (Fin 3) K) (initial : Fin 3 → K)
    (X B C D : K) (x b c d : ℝ)
    (realX : embed X = (x : ℂ)) (realB : embed B = (b : ℂ))
    (realC : embed C = (c : ℂ)) (realD : embed D = (d : ℂ))
    (xOne : X ≠ 1) (nonzero : D ≠ 0) (obstruction : C ^ 3 - B ^ 3 * D ≠ 0)
    (coefficients : guoWilliamsCubicQuadraticCoefficient M = B ∧
      guoWilliamsCubicLinearCoefficient M = (X - 1) * C ∧
      guoWilliamsCubicConstantCoefficient M = (X - 1) ^ 3 * D)
    (cyclicDet : (guoWilliamsCyclicOrbitColumns M initial).det ≠ 0) :
    OrbitConditions M initial := by
  obtain ⟨quad, lin, const⟩ := mapped_coefficients embed M
  have linear : (embed.mapMatrix M).charpoly.coeff 1 = ((x - 1) * c : ℝ) := by
    rw [lin, coefficients.2.1]
    simp [realX, realC]
  have constant : (embed.mapMatrix M).charpoly.coeff 0 = ((x - 1) ^ 3 * d : ℝ) := by
    rw [const, coefficients.2.2]
    simp [realX, realD]
  have xDifference : X - 1 ≠ 0 := sub_ne_zero.mpr xOne
  have constantNonzero : (x - 1) ^ 3 * d ≠ 0 := by
    intro zero
    have image : embed ((X - 1) ^ 3 * D) = 0 := by
      simpa [realX, realD] using congrArg Complex.ofReal zero
    exact (mul_ne_zero (pow_ne_zero 3 xDifference) nonzero)
      (embed.injective (image.trans (map_zero embed).symm))
  have contrast : ((x - 1) * c) ^ 3 ≠ b ^ 3 * ((x - 1) ^ 3 * d) := by
    intro equal
    have image : embed (((X - 1) * C) ^ 3) = embed (B ^ 3 * ((X - 1) ^ 3 * D)) := by
      simpa [realX, realB, realC, realD] using congrArg Complex.ofReal equal
    have scaled := embed.injective image
    have canceled : C ^ 3 = B ^ 3 * D := by
      apply mul_left_cancel₀ (pow_ne_zero 3 xDifference)
      calc
        _ = ((X - 1) * C) ^ 3 := by ring
        _ = B ^ 3 * ((X - 1) ^ 3 * D) := scaled
        _ = _ := by ring
    exact obstruction (sub_eq_zero.mpr canceled)
  obtain ⟨unit, noScalar⟩ := guoWilliamsRealCubic_originalField embed M b
    ((x - 1) * c) ((x - 1) ^ 3 * d) (quad.trans (by rw [coefficients.1, realB]))
    linear constant constantNonzero contrast
  exact ⟨unit, (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr cyclicDet), noScalar⟩

/-- All nonzero real-product quartic parameters in Lemma 44 have
a usable three-coordinate orbit in their original field. -/
theorem some_real_orbit [CharZero K] (embed : K →+* ℂ) (a b : K)
    (nonzero : a * b ≠ 0) (nonRankOne : a * b ≠ 1) (differentPowers : a ^ 4 ≠ b ^ 4)
    (negativeException : ¬ (a * b = -1 ∧ a ^ 4 + b ^ 4 = 0))
    (realProduct : (embed (a * b)).im = 0)
    (realSum : (embed (a ^ 4 + b ^ 4)).im = 0) :
    OrbitConditions (m1 a b) (starter a b) ∨
      OrbitConditions (m4 a b) (starter a b) ∨ OrbitConditions (m5 a b) (starter a b) := by
  let X := a * b
  let Y := a ^ 4 + b ^ 4
  let x := (embed X).re
  let y := (embed Y).re
  have hx : embed X = (x : ℂ) := Complex.ext rfl (by simpa [X] using realProduct)
  have hy : embed Y = (y : ℂ) := Complex.ext rfl (by simpa [Y] using realSum)
  have unequal : Y ^ 2 ≠ 4 * X ^ 4 := by
    intro equal
    apply pow_ne_zero 2 (sub_ne_zero.mpr differentPowers)
    dsimp [X, Y] at equal
    linear_combination equal
  have difference : X - 1 ≠ 0 := sub_ne_zero.mpr nonRankOne
  have differencePower : -(a ^ 4 - b ^ 4) ≠ 0 := neg_ne_zero.mpr (sub_ne_zero.mpr differentPowers)
  rcases some_orbit_test nonzero nonRankOne unequal negativeException with first | fourth | fifth
  · have plus : X + 1 ≠ 0 := left_ne_zero_of_mul first
    have contrast : obstruction1 X Y ≠ 0 := right_ne_zero_of_mul first
    have cyclic : (guoWilliamsCyclicOrbitColumns (m1 a b) (starter a b)).det ≠ 0 := by
      rw [m1_cyclicDet]
      exact mul_ne_zero (mul_ne_zero differencePower (pow_ne_zero 4 difference)) plus
    exact Or.inl (orbit_of_scaledCoefficients embed _ _ X (b1 X Y) (c1 X Y) (d1 X)
      x (b1 x y) (c1 x y) (d1 x) hx (by simp [b1, hx, hy]) (by simp [c1, hx, hy])
      (by simp [d1, hx]) nonRankOne (neg_ne_zero.mpr (pow_ne_zero 2 nonzero)) contrast
      (m1_coefficients a b) cyclic)
  · have detNonzero : d4 X Y ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul fourth)
    have contrast : c4 X Y ^ 3 - b4 X Y ^ 3 * d4 X Y ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul fourth)
    have cyclicNonzero : cyclic4 X Y ≠ 0 := right_ne_zero_of_mul fourth
    have cyclic : (guoWilliamsCyclicOrbitColumns (m4 a b) (starter a b)).det ≠ 0 := by
      rw [m4_cyclicDet]
      exact mul_ne_zero (mul_ne_zero differencePower (pow_ne_zero 4 difference)) cyclicNonzero
    exact Or.inr (Or.inl (orbit_of_scaledCoefficients embed _ _ X (b4 X Y) (c4 X Y) (d4 X Y)
      x (b4 x y) (c4 x y) (d4 x y) hx (by simp [b4, hx, hy, map_ofNat]) (by simp [c4, hx, hy, map_ofNat])
      (by simp [d4, hx, hy, map_ofNat]) nonRankOne detNonzero contrast (m4_coefficients a b) cyclic))
  · have plus : (X + 1) ^ 3 ≠ 0 := left_ne_zero_of_mul fifth
    have test : test5 X Y ≠ 0 := right_ne_zero_of_mul fifth
    have detNonzero : d5 X Y ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul test)
    have contrast : c5 X Y ^ 3 - b5 X Y ^ 3 * d5 X Y ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul test)
    have yTwo : Y + 2 ≠ 0 := right_ne_zero_of_mul test
    have cyclic : (guoWilliamsCyclicOrbitColumns (m5 a b) (starter a b)).det ≠ 0 := by
      rw [m5_cyclicDet]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero differencePower (pow_ne_zero 6 difference)) plus) yTwo
    exact Or.inr (Or.inr (orbit_of_scaledCoefficients embed _ _ X (b5 X Y) (c5 X Y) (d5 X Y)
      x (b5 x y) (c5 x y) (d5 x y) hx (by simp [b5, hx, hy, map_ofNat]) (by simp [c5, hx, hy, map_ofNat])
      (by simp [d5, hx, hy, map_ofNat]) nonRankOne detNonzero contrast (m5_coefficients a b) cyclic))

end SymPlGH.Bridge.KowalczykQuartic
