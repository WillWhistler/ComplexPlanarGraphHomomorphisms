module

public import SymPlGH.Problem.PrimePurifiedPhase

/-!
# The multiplicative map back from the purification

Lemma 18.4. After the purification of Lemma 18.4 every entry of
the purified edge is `ζ p^u` with `ζ` a root of unity and `p^u` a product of
integral powers of distinct primes, while the original entry is `ζ g^u` with
the free generators `g` of the entry group. The map

  `J(ζ p^u) = ζ g^u`

is well defined on the group of products of roots of unity with integral
powers of the primes, multiplicative and fixes every root of unity. It is
applied to factors only, never to sums.

`IsPurified π z` says that `z` lies in that group (`π u` the product of
prime powers with exponent vector `u`), and `transport π γ z` is `J(z)` for
a homomorphism `γ` giving `g^u`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Formula

open scoped BigOperators

section Map

variable {U : Type} [CommGroup U] (π : U →* ℚˣ) (γ : U →* ℂˣ)

/-- `z = ζ π(u)` with `ζ` a root of unity. -/
def IsPurified (z : ℂ) : Prop :=
  ∃ ζ : ℂ, IsOfFinOrder ζ ∧ ∃ u : U, z = ζ * (((π u : ℚˣ) : ℚ) : ℂ)

theorem ne_zero_of_finOrder {ζ : ℂ} (h : IsOfFinOrder ζ) : ζ ≠ 0 := by
  intro h0
  have := IsOfFinOrder.norm_eq_one h
  rw [h0, norm_zero] at this
  exact zero_ne_one this

variable {π}

/-- The decomposition `ζ π(u)` is unique when the values of `π` are positive
and `π` is injective. -/
theorem purified_unique (inj : Function.Injective π) (pos : ∀ u, 0 < ((π u : ℚˣ) : ℚ))
    {ζ ζ' : ℂ} (hζ : IsOfFinOrder ζ) (hζ' : IsOfFinOrder ζ') {u u' : U}
    (h : ζ * (((π u : ℚˣ) : ℚ) : ℂ) = ζ' * (((π u' : ℚˣ) : ℚ) : ℂ)) : u = u' ∧ ζ = ζ' := by
  have hn := congrArg norm h
  rw [norm_mul, norm_mul, IsOfFinOrder.norm_eq_one hζ, IsOfFinOrder.norm_eq_one hζ',
    one_mul, one_mul,
    Complex.norm_ratCast, Complex.norm_ratCast, abs_of_pos (by exact_mod_cast pos u),
    abs_of_pos (by exact_mod_cast pos u')] at hn
  have hq : ((π u : ℚˣ) : ℚ) = ((π u' : ℚˣ) : ℚ) := by exact_mod_cast hn
  have hu : u = u' := inj (Units.ext hq)
  refine ⟨hu, ?_⟩
  subst hu
  have hne : (((π u : ℚˣ) : ℚ) : ℂ) ≠ 0 := by exact_mod_cast (pos u).ne'
  exact mul_right_cancel₀ hne h

variable (π)

open Classical in
/-- The map `J(ζ π(u)) = ζ γ(u)` of Lemma 18.4, and zero off its group. -/
def transport (z : ℂ) : ℂ :=
  if h : IsPurified π z then Classical.choose h * ((γ (Classical.choose (Classical.choose_spec h).2)
    : ℂˣ) : ℂ) else 0

theorem isPurified_mul {z w : ℂ} (hz : IsPurified π z) (hw : IsPurified π w) :
    IsPurified π (z * w) := by
  obtain ⟨ζ, hζ, u, rfl⟩ := hz
  obtain ⟨ζ', hζ', u', rfl⟩ := hw
  refine ⟨ζ * ζ', (Commute.all ζ ζ').isOfFinOrder_mul hζ hζ', u * u', ?_⟩
  rw [map_mul, Units.val_mul]
  push_cast
  ring

theorem isPurified_inv {z : ℂ} (hz : IsPurified π z) : IsPurified π z⁻¹ := by
  obtain ⟨ζ, hζ, u, rfl⟩ := hz
  have hinv : IsOfFinOrder ζ⁻¹ := by
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hζ
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [inv_pow, hpow, inv_one]⟩
  refine ⟨ζ⁻¹, hinv, u⁻¹, ?_⟩
  rw [map_inv, Units.val_inv_eq_inv_val]
  push_cast
  rw [mul_inv]

theorem isPurified_div {z w : ℂ} (hz : IsPurified π z) (hw : IsPurified π w) :
    IsPurified π (z / w) := by
  rw [div_eq_mul_inv]
  exact isPurified_mul π hz (isPurified_inv π hw)

theorem isPurified_of_isOfFinOrder {ζ : ℂ} (hζ : IsOfFinOrder ζ) : IsPurified π ζ :=
  ⟨ζ, hζ, 1, by simp⟩

theorem isPurified_one : IsPurified π 1 := isPurified_of_isOfFinOrder π IsOfFinOrder.one

theorem isPurified_pow {z : ℂ} (hz : IsPurified π z) (n : ℕ) : IsPurified π (z ^ n) := by
  induction n with
  | zero => simpa using isPurified_one π
  | succ n ih => rw [pow_succ]; exact isPurified_mul π ih hz

theorem isPurified_prime (u : U) : IsPurified π (((π u : ℚˣ) : ℚ) : ℂ) :=
  ⟨1, IsOfFinOrder.one, u, (one_mul _).symm⟩

theorem isPurified_ne_zero (pos : ∀ u, 0 < ((π u : ℚˣ) : ℚ)) {z : ℂ} (hz : IsPurified π z) :
    z ≠ 0 := by
  obtain ⟨ζ, hζ, u, rfl⟩ := hz
  exact mul_ne_zero (ne_zero_of_finOrder hζ) (by exact_mod_cast (pos u).ne')

variable {π γ}

theorem transport_eq (inj : Function.Injective π) (pos : ∀ u, 0 < ((π u : ℚˣ) : ℚ))
    {ζ : ℂ} (hζ : IsOfFinOrder ζ) (u : U) :
    transport π γ (ζ * (((π u : ℚˣ) : ℚ) : ℂ)) = ζ * ((γ u : ℂˣ) : ℂ) := by
  have h : IsPurified π (ζ * (((π u : ℚˣ) : ℚ) : ℂ)) := ⟨ζ, hζ, u, rfl⟩
  unfold transport
  simp only [h, ↓reduceDIte]
  obtain ⟨hζ₀, hu₀⟩ := Classical.choose_spec h
  obtain ⟨hu, hz⟩ := purified_unique inj pos hζ₀ hζ (Classical.choose_spec hu₀).symm
  rw [hu, hz]

theorem transport_mul (inj : Function.Injective π) (pos : ∀ u, 0 < ((π u : ℚˣ) : ℚ)) {z w : ℂ}
    (hz : IsPurified π z) (hw : IsPurified π w) :
    transport π γ (z * w) = transport π γ z * transport π γ w := by
  obtain ⟨ζ, hζ, u, rfl⟩ := hz
  obtain ⟨ζ', hζ', u', rfl⟩ := hw
  have e : ζ * (((π u : ℚˣ) : ℚ) : ℂ) * (ζ' * (((π u' : ℚˣ) : ℚ) : ℂ)) =
      (ζ * ζ') * (((π (u * u') : ℚˣ) : ℚ) : ℂ) := by
    rw [map_mul, Units.val_mul]
    push_cast
    ring
  rw [e, transport_eq inj pos ((Commute.all ζ ζ').isOfFinOrder_mul hζ hζ'),
    transport_eq inj pos hζ, transport_eq inj pos hζ', map_mul, Units.val_mul]
  ring

/-- `J` fixes every root of unity. -/
theorem transport_isOfFinOrder (inj : Function.Injective π) (pos : ∀ u, 0 < ((π u : ℚˣ) : ℚ))
    {ζ : ℂ} (hζ : IsOfFinOrder ζ) : transport π γ ζ = ζ := by
  have := transport_eq (γ := γ) inj pos hζ 1
  simpa using this

theorem transport_ne_zero (inj : Function.Injective π) (pos : ∀ u, 0 < ((π u : ℚˣ) : ℚ))
    {z : ℂ} (hz : IsPurified π z) : transport π γ z ≠ 0 := by
  obtain ⟨ζ, hζ, u, rfl⟩ := hz
  rw [transport_eq inj pos hζ]
  exact mul_ne_zero (ne_zero_of_finOrder hζ) (Units.ne_zero _)

theorem transport_inv (inj : Function.Injective π) (pos : ∀ u, 0 < ((π u : ℚˣ) : ℚ))
    {z : ℂ} (hz : IsPurified π z) : transport π γ z⁻¹ = (transport π γ z)⁻¹ := by
  have h := transport_mul (γ := γ) inj pos hz (isPurified_inv π hz)
  rw [mul_inv_cancel₀ (isPurified_ne_zero π pos hz),
    transport_isOfFinOrder inj pos IsOfFinOrder.one] at h
  exact (eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h.symm))

theorem transport_div (inj : Function.Injective π) (pos : ∀ u, 0 < ((π u : ℚˣ) : ℚ))
    {z w : ℂ} (hz : IsPurified π z) (hw : IsPurified π w) :
    transport π γ (z / w) = transport π γ z / transport π γ w := by
  rw [div_eq_mul_inv, transport_mul inj pos hz (isPurified_inv π hw), transport_inv inj pos hw,
    div_eq_mul_inv]

theorem transport_pow (inj : Function.Injective π) (pos : ∀ u, 0 < ((π u : ℚˣ) : ℚ))
    {z : ℂ} (hz : IsPurified π z) (n : ℕ) : transport π γ (z ^ n) = transport π γ z ^ n := by
  induction n with
  | zero => simpa using transport_isOfFinOrder (γ := γ) inj pos IsOfFinOrder.one
  | succ n ih => rw [pow_succ, transport_mul inj pos (isPurified_pow π hz n) hz, ih, pow_succ]

end Map

end SymPlGH.Paper.Formula
