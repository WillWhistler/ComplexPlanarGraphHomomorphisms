module

public import SymPlGH.Structure.Lift.Tests

/-!
# Equal level multisets in all classes

Theorem 20.2 and Lemma 20.3: at `n = 0` the
coefficients are nonnegative counts and each vector is nonzero, so the
proportionality constants of the profile law are one. In particular the multiset of
levels is the same in each class of a shore.

`levelCount A x v` is the number of rows proportional to `x` at level `v`.
`levelCount_eq_of_profileLaw` derives its independence of `x` from the
profile law, using only the residue `n = 0`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure

open scoped BigOperators

variable {l r : ℕ}

/-- The number of rows proportional to `x` at level `v`. -/
def levelCount (A : Fin l → Fin r → ℂ) (x : Fin l) (v : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun x' => RowsProportional A x' x ∧ rowLevel A x' = v)).card

/-- The zeroth row profile is the level count. -/
theorem rowProfile_zero (A : Fin l → Fin r → ℂ) (x : Fin l) (v : ℝ) :
    rowProfile A x 0 v = (levelCount A x v : ℂ) := by
  classical
  unfold rowProfile levelCount
  simp only [pow_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- A positive real root of unity is one. -/
theorem eq_one_of_pos_of_isTorsion {z : ℂ} (hz : IsTorsionOrZero z) (ne : z ≠ 0)
    (re : 0 < z.re) (im : z.im = 0) : z = 1 := by
  rcases hz with h | ⟨k, hk, hpow⟩
  · exact absurd h ne
  have real : z = (z.re : ℂ) := Complex.ext rfl (by simp [im])
  rw [real] at hpow ⊢
  rw [← Complex.ofReal_pow] at hpow
  have h1 : z.re ^ k = 1 := by exact_mod_cast hpow
  have := (pow_eq_one_iff_of_nonneg re.le hk.ne').mp h1
  rw [this]
  simp

/-- Lemma 20.3: under the profile law at `n = 0` the level counts of all
classes agree. -/
theorem levelCount_eq_of_profileLaw {A : Fin l → Fin r → ℂ} (law : RowProfileLaw A)
    (x x' : Fin l) (v : ℝ) : levelCount A x v = levelCount A x' v := by
  classical
  have self : ∀ z, levelCount A z (rowLevel A z) ≠ 0 := by
    intro z
    unfold levelCount
    exact (Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, rowsProportional_refl A z, rfl⟩⟩).ne'
  rcases law 0 with zero | ⟨c, hc, scal⟩
  · exfalso
    have h := congrFun (zero x) (rowLevel A x)
    rw [rowProfile_zero, Pi.zero_apply] at h
    exact self x (by exact_mod_cast h)
  obtain ⟨ω, hω, hx⟩ := scal x
  obtain ⟨ω', hω', hx'⟩ := scal x'
  have ωne : ∀ {z : Fin l} {μ : ℂ}, rowProfile A z 0 = μ • c → μ ≠ 0 := by
    intro z μ h hμ
    have := congrFun h (rowLevel A z)
    rw [rowProfile_zero, hμ, zero_smul, Pi.zero_apply] at this
    exact self z (by exact_mod_cast this)
  have hωne := ωne hx
  have hω'ne := ωne hx'
  obtain ⟨u, hu0⟩ := Function.ne_iff.mp hc
  have hu : c u ≠ 0 := hu0
  have cx := congrFun hx u
  have cx' := congrFun hx' u
  simp only [rowProfile_zero, Pi.smul_apply, smul_eq_mul] at cx cx'
  have countx : levelCount A x u ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero] at cx
    exact mul_ne_zero hωne hu cx.symm
  have countx' : levelCount A x' u ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero] at cx'
    exact mul_ne_zero hω'ne hu cx'.symm
  -- the ratio ω/ω' is a positive real root of unity
  let ρ := ω / ω'
  have ρval : ρ = (levelCount A x u : ℂ) / (levelCount A x' u : ℂ) := by
    simp only [ρ, cx, cx']
    rw [mul_div_mul_right _ _ hu]
  have ρtors : IsTorsionOrZero ρ := by
    rcases hω with h | ⟨k, hk, hp⟩
    · exact absurd h hωne
    rcases hω' with h | ⟨k', hk', hp'⟩
    · exact absurd h hω'ne
    refine Or.inr ⟨k * k', Nat.mul_pos hk hk', ?_⟩
    simp only [ρ, div_pow]
    rw [pow_mul, hp, one_pow, mul_comm k k', pow_mul, hp', one_pow, div_one]
  have real : ρ = (((levelCount A x u : ℝ) / (levelCount A x' u : ℝ) : ℝ) : ℂ) := by
    rw [ρval]
    push_cast
    rfl
  have ρone : ρ = 1 := by
    apply eq_one_of_pos_of_isTorsion ρtors (div_ne_zero hωne hω'ne)
    · rw [real, Complex.ofReal_re]
      exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero countx))
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero countx'))
    · rw [real, Complex.ofReal_im]
  have same : ω = ω' := by
    have := ρone
    simp only [ρ] at this
    exact (div_eq_one_iff_eq hω'ne).mp this
  have prof : rowProfile A x 0 = rowProfile A x' 0 := by rw [hx, hx', same]
  have := congrFun prof v
  rw [rowProfile_zero, rowProfile_zero] at this
  exact_mod_cast this

end SymPlGH.Structure

end
