module

public import SymPlGH.Problem.Odd.OddDerivativeCubeTiedResidue
public import SymPlGH.Problem.Odd.OddDerivativeCubeFourier

/-!
# Physical gauge powers in the tied derivative cube

The face factors account for every original radial occurrence.
Each added pair of paths contributes a whole period at its corner,
so the original signed exponent is exact for the vertex gauges.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.DerivativeCube.Tied

open SymPlGH.TwoSorted.StarCube (Face Corner Axis Arm armFace evenCorner)
open scoped BigOperators Classical

variable {K C : Type*} [Field K]

/-- The portion of the right gauge at the arms of one original face. -/
def faceGaugeGain (period : ℕ) (mark : Axis → ℕ) (gauge : C → K)
    (v : Face) (y : Corner → C) : K :=
  ∏ e ∈ (Finset.univ.filter fun e : Arm => armFace e.1 e.2 = v),
    gauge (y e.1) ^ DerivativeCube.copiesAt period mark e.1 e.2

/-- The face-gauge product uses the exact untied physical corner
exponents, for the private corners and both terminal corners. -/
theorem prod_faceGaugeGain_eq_cornerDegrees (period : ℕ) (mark : Axis → ℕ)
    (gauge : C → K) (y : Corner → C) :
    (∏ v, faceGaugeGain period mark gauge v y) =
      ∏ c : Corner, gauge (y c) ^ (DerivativeCube.plane period mark).val.rightDegree c := by
  unfold faceGaugeGain
  rw [Finset.prod_fiberwise, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro c _
  change (∏ a : Axis, gauge (y c) ^ DerivativeCube.copiesAt period mark c a) = _
  rw [Finset.prod_pow_eq_pow_sum,DerivativeCube.cornerDegree period mark c]
  by_cases parity : evenCorner c = true <;> simp [DerivativeCube.copiesAt,parity]

/-- Each power can also be read from the actual tied graph. -/
theorem cornerGauge_pow_eq_untied (period : ℕ) (mark : Axis → ℕ) (count : ℕ)
    (tieBound : count ≤ period) {gauge : K} (root : gauge ^ period = 1) (c : Corner) :
    gauge ^ (plane period mark count).val.rightDegree c =
      gauge ^ (DerivativeCube.plane period mark).val.rightDegree c := by
  rw [corner_degree period mark count tieBound,pow_add,pow_mul,root,one_pow,mul_one]

/-- The right gauge carried by an even corner has the positive
source stamp, and that at an odd corner its multiplicative inverse. -/
theorem cornerGauge_pow_eq_signed (period : ℕ) (periodPos : 0 < period)
    (mark : Axis → ℕ) (count : ℕ) (tieBound : count ≤ period) (stamp : ℕ)
    (positive : (∑ a, mark a) ≡ stamp [MOD period])
    (negative : (∑ a, (period-mark a)) + stamp ≡ 0 [MOD period])
    {gauge : K} (root : gauge ^ period = 1) (c : Corner) :
    gauge ^ (plane period mark count).val.rightDegree c =
      if evenCorner c then gauge^stamp else (gauge^stamp)⁻¹ := by
  rw [cornerGauge_pow_eq_untied period mark count tieBound root,DerivativeCube.cornerDegree]
  by_cases parity : evenCorner c = true
  · simp only [parity,ite_true]
    exact pow_eq_pow_of_modEq positive root
  · simp only [ite_eq_right parity]
    have live : gauge ≠ 0 := by
      intro hz
      rw [hz,zero_pow periodPos.ne'] at root
      exact zero_ne_one root
    apply (mul_eq_one_iff_eq_inv₀ (pow_ne_zero stamp live)).mp
    rw [← pow_add,pow_eq_pow_of_modEq negative root,pow_zero]

end SymPlGH.TwoSorted.DerivativeCube.Tied
