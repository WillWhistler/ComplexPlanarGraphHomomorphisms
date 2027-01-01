module

public import SymPlGH.Problem.Odd.OddCyclotomicAmplitudeRatios

/-!
# Signs of the twisted cubic cyclotomic moment

An amplitude ratio of order dividing twice an odd conductor
is a sign times a root of order dividing the conductor. The
fourth-power and inverse-square twists cancel the latter.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

/-- The action on a primitive root determines the action on every
root of order dividing the same conductor. -/
theorem zpow_action_of_primitive_root {K : Type*} [Field K]
    (N : ℕ) [NeZero N] (ζ : K) (primitive : IsPrimitiveRoot ζ N)
    (σ : K ≃+* K) (a : ℤ) (action : σ ζ = ζ ^ a) (u : K) (period : u ^ N = 1) :
    σ u = u ^ a := by
  obtain ⟨j, _, rfl⟩ := primitive.eq_pow_of_pow_eq_one period
  rw [map_pow, action, ← zpow_natCast (ζ ^ a) j, ← zpow_mul,
    ← zpow_natCast ζ j, ← zpow_mul, mul_comm a]

private theorem moment_ratio_eq_sign {K : Type*} [Field K] (N : ℕ) (odd : Odd N)
    (ratio : K) (torsion : ratio ^ (2 * N) = 1) (σ₄ σ₂ : K ≃+* K)
    (action₄ : ∀ u, u ^ N = 1 → σ₄ u = u ^ 4)
    (action₂ : ∀ u, u ^ N = 1 → σ₂ u = (u ^ 2)⁻¹) :
    σ₄ ratio * σ₂ ratio ^ 2 = ratio ^ N := by
  let sign := ratio ^ N
  have square : sign ^ 2 = 1 := by
    dsimp only [sign]
    rw [← pow_mul, Nat.mul_comm, torsion]
  have signPow : sign ^ N = sign := by
    obtain ⟨j, hj⟩ := odd
    rw [hj, pow_add, pow_mul, square, one_pow, pow_one, one_mul]
  let u := sign * ratio
  have period : u ^ N = 1 := by
    change (sign * ratio) ^ N = 1
    rw [mul_pow, signPow, show ratio ^ N = sign from rfl, ← pow_two, square]
  have live : u ≠ 0 := by
    intro zero
    rw [zero, zero_pow odd.pos.ne'] at period
    exact zero_ne_one period
  have split : ratio = sign * u := by
    change ratio = sign * (sign * ratio)
    rw [← mul_assoc, ← pow_two, square, one_mul]
  have fixed (σ : K ≃+* K) : σ sign = sign := by
    rcases sq_eq_one_iff.mp square with h | h <;> simp [h]
  have first : σ₄ ratio = sign * u ^ 4 := by
    calc
      _ = σ₄ (sign * u) := congrArg σ₄ split
      _ = _ := by rw [map_mul, fixed, action₄ u period]
  have second : σ₂ ratio = sign * (u ^ 2)⁻¹ := by
    calc
      _ = σ₂ (sign * u) := congrArg σ₂ split
      _ = _ := by rw [map_mul, fixed, action₂ u period]
  have collapse : (sign * (u ^ 2)⁻¹) ^ 2 = (u ^ 4)⁻¹ := by
    rw [mul_pow sign (u ^ 2)⁻¹ 2, square, one_mul, inv_pow, ← pow_mul]
  change σ₄ ratio * σ₂ ratio ^ 2 = sign
  rw [first, second, collapse]
  rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero 4 live), mul_one]

open NumberField

variable {p k : ℕ} [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
variable [IsCyclotomicExtension {p ^ (k + 1)} ℚ K]

/-- A family of integral amplitudes of one prime-power modulus
has one nonzero scale and integer signs after the cubic twist. -/
theorem exists_cyclotomic_moment_signs {A : Type*} (base : A) (g : A → 𝓞 K)
    (odd : Odd (p ^ (k + 1))) (b : ℕ) (σ₀ : K ≃ₐ[ℚ] K)
    (relative : ∀ a, g a * galRestrict ℤ ℚ K (𝓞 K) σ₀ (g a) = (p : 𝓞 K) ^ b)
    (moduli : ∀ a (e : K →+* ℂ), ‖e (g a : K)‖ = ‖e (g base : K)‖)
    (ζ : K) (primitive : IsPrimitiveRoot ζ (p ^ (k + 1))) (σ₄ σ₂ : K ≃+* K)
    (action₄ : σ₄ ζ = ζ ^ (4 : ℤ)) (action₂ : σ₂ ζ = ζ ^ (-2 : ℤ)) :
    ∃ scale : K, scale ≠ 0 ∧ ∃ sign : A → ℤ, (∀ a, sign a = 1 ∨ sign a = -1) ∧
      ∀ a, σ₄ (g a : K) * σ₂ (g a : K) ^ 2 = scale * (sign a : K) := by
  classical
  let N := p ^ (k + 1)
  let _ : NeZero N := NeZero.of_pos odd.pos
  let y : K := g base
  have live : y ≠ 0 := by
    intro zero
    have integral : g base = 0 := RingOfIntegers.ext zero
    have product := relative base
    rw [integral, zero_mul] at product
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) product.symm
  let scale := σ₄ y * σ₂ y ^ 2
  have nonzero : scale ≠ 0 := mul_ne_zero ((map_ne_zero σ₄).mpr live)
    (pow_ne_zero _ ((map_ne_zero σ₂).mpr live))
  have twist₄ (u : K) (period : u ^ N = 1) : σ₄ u = u ^ 4 := by
    exact (zpow_action_of_primitive_root N ζ primitive σ₄ 4 action₄ u period).trans (zpow_natCast u 4)
  have twist₂ (u : K) (period : u ^ N = 1) : σ₂ u = (u ^ 2)⁻¹ := by
    exact (zpow_action_of_primitive_root N ζ primitive σ₂ (-2) action₂ u period).trans
      ((zpow_neg u (2 : ℤ)).trans (congrArg Inv.inv (zpow_natCast u 2)))
  have entry (a : A) : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      σ₄ (g a : K) * σ₂ (g a : K) ^ 2 = scale * (s : K) := by
    let ratio : K := (g a : K) / y
    have period : ratio ^ (2 * N) = 1 :=
      ratio_pow_two_conductor_eq_one (k := k) σ₀ b (g a) (g base) (relative a) (relative base) odd (moduli a)
    have squared : (ratio ^ N) ^ 2 = 1 := by rw [← pow_mul, Nat.mul_comm, period]
    have signed : σ₄ ratio * σ₂ ratio ^ 2 = ratio ^ N :=
      moment_ratio_eq_sign N odd ratio period σ₄ σ₂ twist₄ twist₂
    have split : (g a : K) = ratio * y := (div_mul_cancel₀ (g a : K) live).symm
    have result : σ₄ (g a : K) * σ₂ (g a : K) ^ 2 = scale * (ratio ^ N) := by
      rw [split, map_mul, map_mul, mul_pow, ← signed]
      dsimp only [scale]
      ring
    rcases sq_eq_one_iff.mp squared with one | negOne
    · exact ⟨1, Or.inl rfl, by rw [result, one, Int.cast_one]⟩
    · exact ⟨-1, Or.inr rfl, by rw [result, negOne, Int.cast_neg, Int.cast_one]⟩
  choose sign signed read using entry
  exact ⟨scale, nonzero, sign, signed, read⟩

end SymPlGH.TwoSorted
