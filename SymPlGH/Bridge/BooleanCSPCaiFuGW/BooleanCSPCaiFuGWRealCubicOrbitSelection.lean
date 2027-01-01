module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWCubicOrbitCertificate
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWCubicOrbitMatrices
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWRealQuarticOrbitSelection

/-!
# Projective orbit selection for the real cubic invariants

The exact polynomial alternatives and the real cubic root
criterion work with the original coefficient field.
-/

@[expose] public section

namespace SymPlGH.Bridge.KowalczykCubic

open KowalczykQuartic (starter OrbitConditions orbit_of_scaledCoefficients)

variable {K : Type} [Field K]

/-- Under the nondegeneracy and reality conditions on `a` and `b`, one of the cubic transfer
    matrices `m4`, `m7`, `m9` satisfies the orbit conditions at the starter. -/
theorem some_real_orbit [CharZero K] (embed : K →+* ℂ) (a b : K)
    (nonzero : a * b ≠ 0) (nonRankOne : a * b ≠ 1) (differentPowers : a ^ 3 ≠ b ^ 3)
    (negativeException : ¬ (a * b = -1 ∧ a ^ 3 + b ^ 3 = 0))
    (realProduct : (embed (a * b)).im = 0)
    (realSum : (embed (a ^ 3 + b ^ 3)).im = 0) :
    OrbitConditions (m4 a b) (starter a b) ∨
      OrbitConditions (m7 a b) (starter a b) ∨ OrbitConditions (m9 a b) (starter a b) := by
  let X := a * b
  let Y := a ^ 3 + b ^ 3
  let x := (embed X).re
  let y := (embed Y).re
  have hx : embed X = (x : ℂ) := Complex.ext rfl (by simpa [X] using realProduct)
  have hy : embed Y = (y : ℂ) := Complex.ext rfl (by simpa [Y] using realSum)
  have difference : X - 1 ≠ 0 := sub_ne_zero.mpr nonRankOne
  have powers : b ^ 3 - a ^ 3 ≠ 0 := sub_ne_zero.mpr differentPowers.symm
  rcases some_orbit_test nonzero nonRankOne negativeException with four | seven | nine
  · have cyclic : (guoWilliamsCyclicOrbitColumns (m4 a b) (starter a b)).det ≠ 0 := by
      rw [m4_cyclicDet]
      exact mul_ne_zero (pow_ne_zero 4 difference) powers
    exact Or.inl (orbit_of_scaledCoefficients embed _ _ X (b4 X Y) (c4 X Y) (d4 X)
      x (b4 x y) (c4 x y) (d4 x) hx (by simp [b4, hx, hy]) (by simp [c4, hx, hy])
      (by simp [d4, hx]) nonRankOne (left_ne_zero_of_mul four) (right_ne_zero_of_mul four)
      (m4_coefficients a b) cyclic)
  · have detNonzero : d7 X Y ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul seven)
    have contrast : c7 X Y ^ 3 - b7 X Y ^ 3 * d7 X Y ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul seven)
    have cyclic : (guoWilliamsCyclicOrbitColumns (m7 a b) (starter a b)).det ≠ 0 := by
      rw [m7_cyclicDet]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 5 difference) powers) (right_ne_zero_of_mul seven)
    exact Or.inr (Or.inl (orbit_of_scaledCoefficients embed _ _ X (b7 X Y) (c7 X Y) (d7 X Y)
      x (b7 x y) (c7 x y) (d7 x y) hx (by simp [b7, hx, hy, map_ofNat]) (by simp [c7, hx, hy, map_ofNat])
      (by simp [d7, hx, hy, map_ofNat]) nonRankOne detNonzero contrast (m7_coefficients a b) cyclic))
  · have detNonzero : d9 X Y ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul nine)
    have contrast : c9 X Y ^ 3 - b9 X Y ^ 3 * d9 X Y ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul nine)
    have cyclic : (guoWilliamsCyclicOrbitColumns (m9 a b) (starter a b)).det ≠ 0 := by
      rw [m9_cyclicDet]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 6 difference) powers) (right_ne_zero_of_mul nine)
    exact Or.inr (Or.inr (orbit_of_scaledCoefficients embed _ _ X (b9 X Y) (c9 X Y) (d9 X Y)
      x (b9 x y) (c9 x y) (d9 x y) hx (by simp [b9, hx, hy, map_ofNat]) (by simp [c9, hx, hy, map_ofNat])
      (by simp [d9, hx, hy, map_ofNat]) nonRankOne detNonzero contrast (m9_coefficients a b) cyclic))

end SymPlGH.Bridge.KowalczykCubic
