module

public import Mathlib

/-!
# The directed edge value for a torsion-twin grid

The second bundle is supported on equal grid labels. At its private
junction the two phase exponents add to a multiple of the period.
Summing its twin labels gives the uniform private multiplicity.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open scoped BigOperators Classical

variable {S L R Y K : Type} [Fintype S] [Fintype R] [Fintype Y] [Field K]

private theorem powerSumPeriod_eq_one {a : K} {P m n : ℕ}
    (phase : a ^ P = 1) (period : P ∣ m + n) : a ^ m * a ^ n = 1 := by
  obtain ⟨k, hk⟩ := period
  rw [← pow_add, hk, pow_mul, phase, one_pow]

private theorem periodPower_inv {a : K} {P m n : ℕ}
    (phase : a ^ P = 1) (period : P ∣ m + n) : a ^ n = (a ^ m)⁻¹ := by
  have product := powerSumPeriod_eq_one phase period
  have nonzero : a ^ m ≠ 0 := by
    intro h
    rw [h, zero_mul] at product
    exact zero_ne_one product
  have divided : a ^ n = 1 / a ^ m := by
    apply (eq_div_iff nonzero).mpr
    rw [mul_comm, product]
  simpa only [one_div] using divided

/-- The two-bundle value equals the directed normalized phase and
kernel, with opposite twin powers at its old endpoints. -/
theorem directedTorsionTwinEdge_value
    (site : L → S) (eR : R ≃ S × Y)
    (a : L → K) (c : R → K) (Ψ V : S → S → K)
    {P m n : ℕ} (positive : 0 < n) (period : P ∣ m + n)
    (leftPhase : ∀ x, a x ^ P = 1) (rightPhase : ∀ z, c z ^ P = 1)
    (diagonalPhase : ∀ s, Ψ s s ^ P = 1)
    (x y : L) :
    (∑ z : R, (a x * c z * Ψ (site x) (eR z).1 * V (site x) (eR z).1) ^ m *
      (if site y = (eR z).1 then a y * c z * Ψ (site y) (eR z).1 else 0) ^ n) =
      (Fintype.card Y : K) * a x ^ m * (a y ^ m)⁻¹ *
        (Ψ (site x) (site y) / Ψ (site y) (site y)) ^ m * V (site x) (site y) ^ m := by
  classical
  let reduced := a x ^ m * (a y ^ m)⁻¹ *
    (Ψ (site x) (site y) / Ψ (site y) (site y)) ^ m * V (site x) (site y) ^ m
  let W (z : R) :=
    (a x * c z * Ψ (site x) (eR z).1 * V (site x) (eR z).1) ^ m *
      (if site y = (eR z).1 then a y * c z * Ψ (site y) (eR z).1 else 0) ^ n
  have step (z : R) : W z = if (eR z).1 = site y then reduced else 0 := by
    by_cases equal : (eR z).1 = site y
    · simp only [W, equal, ite_true]
      calc
        _ = a x ^ m * a y ^ n * (c z ^ m * c z ^ n) *
            (Ψ (site x) (site y) ^ m * Ψ (site y) (site y) ^ n) *
              V (site x) (site y) ^ m := by
          simp only [mul_pow]
          ac_rfl
        _ = reduced := by
          rw [powerSumPeriod_eq_one (rightPhase z) period,
            periodPower_inv (leftPhase y) period, periodPower_inv (diagonalPhase _) period,
            mul_one]
          dsimp only [reduced]
          rw [div_pow, div_eq_mul_inv]
    · simp [W, Ne.symm equal, equal, zero_pow positive.ne']
  change (∑ z : R, W z) = _
  calc
    _ = ∑ z : S × Y, if z.1 = site y then reduced else 0 :=
      Fintype.sum_equiv eR _ _ step
    _ = ∑ s : S, ∑ _t : Y, if s = site y then reduced else 0 :=
      Fintype.sum_prod_type _
    _ = ∑ _t : Y, reduced := by
      rw [Finset.sum_eq_single (site y)]
      · simp
      · intro s _ hs
        simp [hs]
      · simp
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, reduced]
      ac_rfl

end SymPlGH.TwoSorted
