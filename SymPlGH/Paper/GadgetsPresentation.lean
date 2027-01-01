module

public import SymPlGH.Paper.Gadgets

/-!
# What a choice of presentation changes

A twinned Hadamard matrix `M` does not determine its presentation
`M x y = c θ x θ y H (a x) (a y)`: for roots of unity `ζ_a` the replacement
`θ x ↦ ζ_{a x} θ x`, `H a b ↦ H a b / (ζ_a ζ_b)` leaves `M` unchanged
(`TwinnedHadamard.shift`). It multiplies the moment `μ_a(d)` by `ζ_a ^ d`
(`moment_shift`).

Conversely, any two presentations of one matrix have the same twin classes
(two colours are twins exactly when their rows of `M` are proportional), and
on each class the phases of the two presentations differ by one root of unity.
So the moments of the class of a colour in two presentations differ by the
powers `ζ ^ d` of one root of unity (`moment_of_presentations`): which moments
vanish, and their absolute values, are determined by `M`
(`moment_eq_zero_iff_of_presentations`, `norm_moment_of_presentations`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement
open scoped BigOperators

/-! ### Roots of unity -/

/-- A root of unity has absolute value one under every complex embedding. -/
theorem IsRootOfUnity.norm_map {z : Qbar} (hz : IsRootOfUnity z) (ι : Qbar →+* ℂ) :
    ‖ι z‖ = 1 := by
  obtain ⟨n, hn, hzn⟩ := hz
  exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hzn, map_one]) hn.ne'

namespace TwinnedHadamard

variable {q : ℕ} {M : Fin q → Fin q → Qbar}

/-! ### Moving roots of unity between the phases and the Hadamard factor -/

/-- **The change of presentation** by roots of unity `ζ_a`, one per twin class:
the phases become `ζ_{a x} θ x` and the Hadamard factor `H a b / (ζ_a ζ_b)`.
The matrix is unchanged. -/
def shift (T : TwinnedHadamard M) (ζ : Fin T.order → Qbar) (hζ : ∀ a, IsRootOfUnity (ζ a)) :
    TwinnedHadamard M where
  order := T.order
  order_pos := T.order_pos
  core := Matrix.of fun a b => T.core a b / (ζ a * ζ b)
  core_hadamard := by
    refine ⟨fun a b => ((T.core_hadamard.1 a b).div ((hζ a).mul (hζ b))), fun a b => ?_⟩
    have hz : ∀ a, ζ a ≠ 0 := fun a => (hζ a).ne_zero
    have key : ∀ k, Matrix.of (fun a b => T.core a b / (ζ a * ζ b)) a k *
        (Matrix.of (fun a b => T.core a b / (ζ a * ζ b)) b k)⁻¹ =
        ζ b / ζ a * (T.core a k * (T.core b k)⁻¹) := by
      intro k
      have := hz a
      have := hz b
      have := hz k
      have := T.core_ne_zero b k
      simp only [Matrix.of_apply]
      field_simp
    simp only [key]
    rw [← Finset.mul_sum, T.core_orthogonal]
    split_ifs with hab
    · subst hab
      rw [div_self (hz a), one_mul]
    · rw [mul_zero]
  core_symmetric a b := by
    simp only [Matrix.of_apply, T.core_symmetric a b, mul_comm (ζ a)]
  twinClass := T.twinClass
  twinSize := T.twinSize
  twinSize_pos := T.twinSize_pos
  twinClass_card := T.twinClass_card
  scale := T.scale
  scale_ne_zero := T.scale_ne_zero
  phase x := ζ (T.twinClass x) * T.phase x
  phase_root x := (hζ _).mul (T.phase_root x)
  entry x y := by
    have := (hζ (T.twinClass x)).ne_zero
    have := (hζ (T.twinClass y)).ne_zero
    simp only [Matrix.of_apply]
    rw [T.entry]
    field_simp

/-- **Moving roots of unity multiplies the moments**: after the change of
presentation by `ζ`, the moment of the class `a` at the degree `d` is
`ζ_a ^ d μ_a(d)`. -/
theorem moment_shift (T : TwinnedHadamard M) (ζ : Fin T.order → Qbar)
    (hζ : ∀ a, IsRootOfUnity (ζ a)) (a : Fin T.order) (d : ℕ) :
    (T.shift ζ hζ).moment a d = ζ a ^ d * T.moment a d := by
  unfold moment
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' : T.twinClass x = a := (Finset.mem_filter.mp hx).2
  change (ζ (T.twinClass x) * T.phase x) ^ d = _
  rw [hx', mul_pow]

theorem moment_shift_eq_zero_iff (T : TwinnedHadamard M) (ζ : Fin T.order → Qbar)
    (hζ : ∀ a, IsRootOfUnity (ζ a)) (a : Fin T.order) (d : ℕ) :
    (T.shift ζ hζ).moment a d = 0 ↔ T.moment a d = 0 := by
  rw [moment_shift, mul_eq_zero, or_iff_right (pow_ne_zero _ (hζ a).ne_zero)]

/-! ### Two presentations of one matrix -/

/-- **Twins are the colours with proportional rows**: two colours lie in one
twin class exactly when their rows of the matrix are proportional. -/
theorem twinClass_eq_iff_proportional (T : TwinnedHadamard M) (x y : Fin q) :
    T.twinClass x = T.twinClass y ↔ ∃ r : Qbar, ∀ z, M x z = r * M y z := by
  constructor
  · intro h
    refine ⟨T.phase x / T.phase y, fun z => ?_⟩
    have := T.phase_ne_zero y
    rw [T.entry, T.entry, h]
    field_simp
  · rintro ⟨r, hr⟩
    by_contra hne
    have hk : ∀ k, T.core (T.twinClass x) k * (T.core (T.twinClass y) k)⁻¹ =
        r * T.phase y / T.phase x := by
      intro k
      obtain ⟨z, rfl⟩ := T.twinClass_surjective k
      have h := hr z
      rw [T.entry, T.entry] at h
      have key : T.core (T.twinClass x) (T.twinClass z) * T.phase x =
          r * T.phase y * T.core (T.twinClass y) (T.twinClass z) :=
        mul_left_cancel₀ (mul_ne_zero T.scale_ne_zero (T.phase_ne_zero z)) (by linear_combination h)
      rw [eq_div_iff (T.phase_ne_zero x), mul_right_comm, key, mul_assoc,
        mul_inv_cancel₀ (T.core_ne_zero _ _), mul_one]
    have horth := T.core_orthogonal (T.twinClass x) (T.twinClass y)
    simp only [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hne, ↓reduceIte,
      nsmul_eq_mul] at horth
    have hm : (T.order : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr T.order_pos.ne'
    have hs : r * T.phase y / T.phase x = 0 := (mul_eq_zero.mp horth).resolve_left hm
    obtain ⟨z, hz⟩ := T.twinClass_surjective (T.twinClass x)
    have h0 := hk (T.twinClass x)
    rw [hs] at h0
    exact mul_ne_zero (T.core_ne_zero _ _) (inv_ne_zero (T.core_ne_zero _ _)) h0

/-- **The twin classes are determined by the matrix**: any two presentations
have the same twin classes. -/
theorem twinClass_eq_iff_of_presentations (T₁ T₂ : TwinnedHadamard M) (x y : Fin q) :
    T₁.twinClass x = T₁.twinClass y ↔ T₂.twinClass x = T₂.twinClass y := by
  rw [twinClass_eq_iff_proportional, twinClass_eq_iff_proportional]

/-- On a twin class the phases of two presentations are proportional. -/
theorem phase_of_presentations (T₁ T₂ : TwinnedHadamard M) {x y : Fin q}
    (h : T₁.twinClass y = T₁.twinClass x) :
    T₂.phase y = T₂.phase x / T₁.phase x * T₁.phase y := by
  have h₂ : T₂.twinClass y = T₂.twinClass x := (twinClass_eq_iff_of_presentations T₁ T₂ y x).mp h
  have e₁ := T₁.entry y x
  have e₂ := T₂.entry y x
  have f₁ := T₁.entry x x
  have f₂ := T₂.entry x x
  rw [h] at e₁
  rw [h₂] at e₂
  have := T₁.phase_ne_zero x
  have := T₂.phase_ne_zero x
  have := T₁.scale_ne_zero
  have := T₂.scale_ne_zero
  have := T₁.core_ne_zero (T₁.twinClass x) (T₁.twinClass x)
  have := T₂.core_ne_zero (T₂.twinClass x) (T₂.twinClass x)
  have hM : M x x ≠ 0 := by
    rw [f₁]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero T₁.scale_ne_zero (T₁.phase_ne_zero x))
      (T₁.phase_ne_zero x)) (T₁.core_ne_zero _ _)
  -- `M y x / M x x` is the ratio of the phases in either presentation
  have r₁ : M y x * T₁.phase x = T₁.phase y * M x x := by rw [e₁, f₁]; ring
  have r₂ : M y x * T₂.phase x = T₂.phase y * M x x := by rw [e₂, f₂]; ring
  have := mul_left_cancel₀ hM (show M x x * (T₂.phase y * T₁.phase x) =
    M x x * (T₂.phase x * T₁.phase y) by linear_combination T₂.phase x * r₁ - T₁.phase x * r₂)
  rw [div_mul_eq_mul_div, eq_div_iff (T₁.phase_ne_zero x)]
  exact this

/-- **Two presentations have proportional moments**: for any two presentations
of one matrix and any colour `x`, there is a root of unity `ζ` such that the
moments of the class of `x` satisfy `μ₂(d) = ζ ^ d μ₁(d)` at every degree. -/
theorem moment_of_presentations (T₁ T₂ : TwinnedHadamard M) (x : Fin q) :
    ∃ ζ : Qbar, IsRootOfUnity ζ ∧
      ∀ d, T₂.moment (T₂.twinClass x) d = ζ ^ d * T₁.moment (T₁.twinClass x) d := by
  refine ⟨T₂.phase x / T₁.phase x, (T₂.phase_root x).div (T₁.phase_root x), fun d => ?_⟩
  unfold moment
  have hset : (Finset.univ.filter fun y => T₂.twinClass y = T₂.twinClass x) =
      Finset.univ.filter fun y => T₁.twinClass y = T₁.twinClass x := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (twinClass_eq_iff_of_presentations T₁ T₂ y x).symm
  rw [hset, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [phase_of_presentations T₁ T₂ (Finset.mem_filter.mp hy).2, mul_pow]

/-- **Which moments vanish is determined by the matrix.** -/
theorem moment_eq_zero_iff_of_presentations (T₁ T₂ : TwinnedHadamard M) (x : Fin q) (d : ℕ) :
    T₂.moment (T₂.twinClass x) d = 0 ↔ T₁.moment (T₁.twinClass x) d = 0 := by
  obtain ⟨ζ, hζ, h⟩ := moment_of_presentations T₁ T₂ x
  rw [h d, mul_eq_zero, or_iff_right (pow_ne_zero _ hζ.ne_zero)]

/-- **The absolute values of the moments are determined by the matrix**,
under every complex embedding. -/
theorem norm_moment_of_presentations (T₁ T₂ : TwinnedHadamard M) (ι : Qbar →+* ℂ) (x : Fin q)
    (d : ℕ) : ‖ι (T₂.moment (T₂.twinClass x) d)‖ = ‖ι (T₁.moment (T₁.twinClass x) d)‖ := by
  obtain ⟨ζ, hζ, h⟩ := moment_of_presentations T₁ T₂ x
  rw [h d, map_mul, norm_mul, map_pow, norm_pow, hζ.norm_map, one_pow, one_mul]

end TwinnedHadamard

end SymPlGH.Paper
