module

public import SymPlGH.Problem.Odd.OddDerivativeCubeMixedFace

/-!
# Signed prime bundles from the complementary entry power

The even bundle reads the given complementary power at its printed
unit exponent. At an odd corner the full-period root law inverts
all three factors, including both physical side gauges.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.DerivativeCube.Tied

open SymPlGH.TwoSorted.StarCube (Corner Axis evenCorner)
open scoped Classical

/-- The actual positive and negative arm powers follow from the
complementary power chart on a single edge. -/
theorem signedBundleRead_of_complementaryPower {A : Type*} [AddCommGroup A]
    {l r : ℕ} (P : Presentation l r) (embed : P.field.K →+* ℂ)
    (period complement : ℕ) (periodPos : 0 < period)
    (mark unit : Axis → ℕ) (bounds : ∀ a, mark a ≤ period)
    (bundle : ∀ a, mark a = complement * unit a)
    (left : Fin l → AddChar A ℂ) (right : Fin r → A) (aGauge : Fin l → ℂ) (bGauge : Fin r → ℂ)
    (edgeRoot : ∀ i j, P.block i j ^ period = 1)
    (leftRoot : ∀ i, aGauge i ^ period = 1) (rightRoot : ∀ j, bGauge j ^ period = 1)
    (read : ∀ i j, embed (P.block i j ^ complement) =
      aGauge i ^ complement * bGauge j ^ complement * left i (right j))
    (i : Fin l) (j : Fin r) (c : Corner) (a : Axis) :
    embed (P.block i j ^ DerivativeCube.copiesAt period mark c a) =
      aGauge i ^ DerivativeCube.copiesAt period mark c a *
      bGauge j ^ DerivativeCube.copiesAt period mark c a *
      left i (if evenCorner c then unit a • right j else -(unit a • right j)) := by
  have positive : embed (P.block i j ^ mark a) =
      aGauge i ^ mark a * bGauge j ^ mark a * left i (unit a • right j) := by
    rw [bundle a,pow_mul,map_pow,read i j]
    simp only [mul_pow,← pow_mul,AddChar.map_nsmul_eq_pow]
  have inverse {z : ℂ} (root : z ^ period = 1) : z ^ (period - mark a) = (z ^ mark a)⁻¹ := by
    have live : z ≠ 0 := fun h => by rw [h,zero_pow periodPos.ne'] at root; exact zero_ne_one root
    apply (mul_eq_one_iff_eq_inv₀ (pow_ne_zero _ live)).mp
    rw [← pow_add,Nat.sub_add_cancel (bounds a),root]
  by_cases parity : evenCorner c = true
  · simpa only [DerivativeCube.copiesAt,parity,ite_true] using positive
  · simp only [DerivativeCube.copiesAt,ite_eq_right parity,map_pow,AddChar.map_neg_eq_inv]
    have periodic : embed (P.block i j) ^ period = 1 := by rw [← map_pow,edgeRoot,map_one]
    rw [inverse periodic,inverse (leftRoot i),inverse (rightRoot j),← map_pow,positive,mul_inv_rev,mul_inv_rev]
    simp only [mul_assoc,mul_comm]

end SymPlGH.TwoSorted.DerivativeCube.Tied
