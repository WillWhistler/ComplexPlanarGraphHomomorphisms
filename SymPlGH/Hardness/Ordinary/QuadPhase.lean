module

public import SymPlGH.Hardness.Ordinary.ChartData
public import SymPlGH.Hardness.Ordinary.GaussSum
public import SymPlGH.Hardness.Ordinary.Conditioning

/-!
# Proper `ℤ/4` quadratic phases

Section 34 (the group `Q_e`).

A proper quadratic phase `i^{l(x)} (-1)^{Q(x)}` (`IsQuadPhase`) is
`ipow (Σ_c l_c x_c + 2 Σ_{c,d} Q_{cd} x_c x_d)` (`isQuadPhase_iff`); these
phases form a group: `IsQuadPhase.mul`, `IsQuadPhase.inv`,
`isQuadPhase_one`; and `i^{|x|}` is one of them (`isQuadPhase_ipowHamming`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open scoped BigOperators Matrix ComplexConjugate

/-- Twice a bit is its own negative in `ZMod 4`. -/
theorem twoEmb_neg' (x : ZMod 2) : -twoEmb x = twoEmb x := by
  revert x; decide

variable {e : ℕ}

/-- The linear part `Σ_c l_c x_c` in `ℤ/4`. -/
def linSum (l : Fin e → ZMod 4) (x : Cube e) : ZMod 4 := ∑ c, l c * ((x c).val : ZMod 4)

/-- The quadratic part `Σ_{c,d} Q_{cd} x_c x_d` in `𝔽₂`. -/
def quadSum (Q : Fin e → Fin e → ZMod 2) (x : Cube e) : ZMod 2 := ∑ c, ∑ d, Q c d * x c * x d

/-- `(-1) ^ b` for a bit `b` is `i` raised to twice `b`. -/
theorem neg_one_pow_val (b : ZMod 2) : ((-1 : ℂ) ^ b.val) = ipow (twoEmb b) := by
  fin_cases b
  · change (-1 : ℂ) ^ ((0 : ZMod 2).val) = Complex.I ^ ((2 * ((0 : ZMod 2).val : ZMod 4)).val)
    rw [show (2 * ((0 : ZMod 2).val : ZMod 4)).val = 0 by decide, show (0 : ZMod 2).val = 0 by decide]
    simp
  · simp only [twoEmb, ipow, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    change (-1 : ℂ) ^ 1 = Complex.I ^ ((2 * ((1 : ZMod 2).val : ZMod 4)).val)
    rw [show (2 * ((1 : ZMod 2).val : ZMod 4)).val = 2 by decide, Complex.I_sq, pow_one]

/-- A function on the cube is a proper quadratic phase exactly when it is `i ^ (l · x + 2 Q(x))`
    for some linear `l` in `ZMod 4` and quadratic `Q` in `ZMod 2`. -/
theorem isQuadPhase_iff (f : Cube e → ℂ) :
    IsQuadPhase f ↔ ∃ (l : Fin e → ZMod 4) (Q : Fin e → Fin e → ZMod 2),
      ∀ x, f x = ipow (linSum l x + twoEmb (quadSum Q x)) := by
  constructor
  · rintro ⟨l, Q, h⟩
    refine ⟨l, Q, fun x => ?_⟩
    rw [h x, ipow_add, ← neg_one_pow_val]
    rfl
  · rintro ⟨l, Q, h⟩
    refine ⟨l, Q, fun x => ?_⟩
    rw [h x, ipow_add, ← neg_one_pow_val]
    rfl

/-- The product of two quadratic phases is a quadratic phase. -/
theorem IsQuadPhase.mul {f g : Cube e → ℂ} (hf : IsQuadPhase f) (hg : IsQuadPhase g) :
    IsQuadPhase fun x => f x * g x := by
  rw [isQuadPhase_iff] at *
  obtain ⟨l, Q, hf⟩ := hf
  obtain ⟨l', Q', hg⟩ := hg
  refine ⟨l + l', Q + Q', fun x => ?_⟩
  rw [hf, hg, ← ipow_add]
  congr 1
  simp only [linSum, quadSum, Pi.add_apply, add_mul, Finset.sum_add_distrib, map_add]
  ring

/-- The inverse of a quadratic phase is a quadratic phase. -/
theorem IsQuadPhase.inv {f : Cube e → ℂ} (hf : IsQuadPhase f) : IsQuadPhase fun x => (f x)⁻¹ := by
  rw [isQuadPhase_iff] at *
  obtain ⟨l, Q, hf⟩ := hf
  refine ⟨-l, Q, fun x => ?_⟩
  rw [hf]
  have hneg : linSum (-l) x + twoEmb (quadSum Q x) = -(linSum l x + twoEmb (quadSum Q x)) := by
    simp only [linSum, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    have := twoEmb_neg' (quadSum Q x)
    linear_combination (-1 : ZMod 4) * this
  rw [hneg, ipow_neg]
  have h1 := ipow_mul_conj (linSum l x + twoEmb (quadSum Q x))
  exact (eq_inv_of_mul_eq_one_right h1).symm

/-- The constant one is a quadratic phase. -/
theorem isQuadPhase_one : IsQuadPhase (fun _ : Cube e => (1 : ℂ)) := by
  rw [isQuadPhase_iff]
  exact ⟨0, 0, fun x => by simp [linSum, quadSum, ipow_zero]⟩

/-- The function `x ↦ i ^ |x|` is a quadratic phase. -/
theorem isQuadPhase_ipowHamming : IsQuadPhase (fun x : Cube e => Complex.I ^ hamming x) := by
  rw [isQuadPhase_iff]
  refine ⟨fun _ => 1, 0, fun x => ?_⟩
  simp only [quadSum, Pi.zero_apply, zero_mul, Finset.sum_const_zero, map_zero, add_zero, linSum,
    one_mul]
  have hval : ∀ b : ZMod 2, ((b.val : ZMod 4)) = if b ≠ 0 then 1 else 0 := by decide
  simp only [hval]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp only [ipow, hamming]
  rw [ZMod.val_natCast, I_pow_mod_four]

end SymPlGH.Hardness.Ordinary
