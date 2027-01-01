module

public import SymPlGH.Decision.Branch.PrimIdx
public import SymPlGH.Decision.Branch.PrimQuad

/-!
# Tools for the completeness of Lemma 45.1

* `quadIdx_of_quadCheck`, `quadIdx_of_easyMark`: the numbered quadratic test from the test on
  the group (converse of `quadCheck_of_quadIdx`).
* `pow_two_part`: for `x` with `x^N = 1`, `x^{2^ν} = (x^{2^t})^K` for a natural `K`, where
  `2^ν` is the two-part of `N`.
* `pow_eq_one_gcd`: a number killed by two exponents is killed by their gcd.
-/

@[expose] public section

namespace SymPlGH.Decision.Branch

open scoped ComplexConjugate

variable {m : ℕ} {T : Fin m → Fin m → ℂ} {J : Type*} [CommGroup J]

/-- **The numbered quadratic test from the test on the group.** -/
theorem quadIdx_of_quadCheck (e : Fin m ≃ J) (hrel : ∀ x g a, e x * e g = e a ↔ SRel T x g a)
    {f : Fin m → ℂ} (h : QuadCheck (fun j : Additive J => f (e.symm j.toMul))) : QuadIdx T f := by
  rcases h with h0 | ⟨hcos, hmod, hind⟩
  · exact .inl fun a => by simpa using h0 (Additive.ofMul (e a))
  beta_reduce at hcos hmod hind
  refine .inr ⟨fun x y z a c hxz hay hx hy hz => ?_, fun x y hx hy => ?_,
    fun x x' g h xg xh xgh x'g x'h x'gh e1 e2 e3 e4 e5 e6 hx hx' hxg hxh hx'g hx'h => ?_⟩
  · have r1 := (hrel _ _ _).2 hxz
    have r2 := (hrel _ _ _).2 hay
    have := hcos (Additive.ofMul (e x)) (Additive.ofMul (e y)) (Additive.ofMul (e z))
      (by simpa using hx) (by simpa using hy) (by simpa using hz)
    have ea : e a = e x * e z * (e y)⁻¹ := by rw [r1, ← r2]; group
    convert this using 2
    rw [show Additive.ofMul (e x) - Additive.ofMul (e y) + Additive.ofMul (e z) = Additive.ofMul (e a) by
      rw [ea]; simp [← ofMul_div, ← ofMul_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]]
    simp
  · simpa using hmod (Additive.ofMul (e x)) (Additive.ofMul (e y)) (by simpa using hx) (by simpa using hy)
  · have r1 := (hrel _ _ _).2 e1
    have r2 := (hrel _ _ _).2 e2
    have r3 := (hrel _ _ _).2 e3
    have r4 := (hrel _ _ _).2 e4
    have r5 := (hrel _ _ _).2 e5
    have r6 := (hrel _ _ _).2 e6
    have := hind (Additive.ofMul (e x)) (Additive.ofMul (e x')) (Additive.ofMul (e g))
      (Additive.ofMul (e h))
      (by simpa using hx) (by simpa using hx')
      (by rw [← ofMul_mul, r1]; simpa using hxg) (by rw [← ofMul_mul, r2]; simpa using hxh)
      (by rw [← ofMul_mul, r4]; simpa using hx'g) (by rw [← ofMul_mul, r5]; simpa using hx'h)
    simp only [← ofMul_mul, r1, r2, r4, r5, r3, r6, toMul_ofMul, Equiv.symm_apply_apply] at this
    exact this

/-- **The numbered quadratic test from a zero-or-quadratic-coset mark.** -/
theorem quadIdx_of_easyMark (e : Fin m ≃ J) (hrel : ∀ x g a, e x * e g = e a ↔ SRel T x g a)
    {f : Fin m → ℂ} (h : SymPlGH.Core.GroupCopyEasyMark (fun j : Additive J => f (e.symm j.toMul))) :
    QuadIdx T f :=
  quadIdx_of_quadCheck e hrel (quadCheck_of_easyMark h)

/-- A number killed by two exponents is killed by their gcd. -/
theorem pow_eq_one_gcd {M : Type*} [Group M] {x : M} {a b : ℕ} (ha : x ^ a = 1) (hb : x ^ b = 1) :
    x ^ Nat.gcd a b = 1 :=
  (orderOf_dvd_iff_pow_eq_one.1 (Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one ha) (orderOf_dvd_of_pow_eq_one hb)))

/-- If `x ^ a = 1` and `a ∣ b`, then `x ^ b = 1`. -/
theorem pow_eq_one_of_dvd' {M : Type*} [Monoid M] {x : M} {a b : ℕ} (ha : x ^ a = 1) (h : a ∣ b) :
    x ^ b = 1 := by
  obtain ⟨k, rfl⟩ := h; rw [pow_mul, ha, one_pow]

/-- The two-part of `N` as a power of a two-power exponent: for `x^N = 1` with `N = 2^ν o`,
`o` odd, `x^{2^ν} = (x^{2^t})^K` for some `K`. -/
theorem pow_two_part {M : Type*} [Monoid M] (t ν o : ℕ) (ho : Odd o) :
    ∃ K : ℕ, 0 < K ∧ ∀ x : M, x ^ (2 ^ ν * o) = 1 → x ^ (2 ^ ν) = (x ^ (2 ^ t)) ^ K := by
  rcases le_or_gt t ν with h | h
  · refine ⟨2 ^ (ν - t), by positivity, fun x _ => ?_⟩
    rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' h]
  · refine ⟨(2 ^ (t - ν)) ^ (Nat.totient o - 1), by positivity, fun x hx => ?_⟩
    have hc : Nat.Coprime (2 ^ (t - ν)) o :=
      Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 ho)
    have euler := Nat.ModEq.pow_totient hc
    have tpos : 0 < Nat.totient o := Nat.totient_pos.2 ho.pos
    have key : 2 ^ t * (2 ^ (t - ν)) ^ (Nat.totient o - 1) = 2 ^ ν * (2 ^ (t - ν)) ^ Nat.totient o := by
      rw [show t = ν + (t - ν) by omega, pow_add, Nat.add_sub_cancel_left, mul_assoc, ← pow_succ',
        Nat.sub_add_cancel tpos]
    rw [← pow_mul, key]
    -- `(2^(t-ν))^{φ(o)} = 1 + o·k`
    obtain ⟨k, hk⟩ : ∃ k, (2 ^ (t - ν)) ^ Nat.totient o = 1 + o * k := by
      have h1 : 1 ≤ (2 ^ (t - ν)) ^ Nat.totient o := Nat.one_le_pow _ _ (by positivity)
      have := (Nat.modEq_iff_dvd' h1).1 euler.symm
      obtain ⟨k, hk⟩ := this
      exact ⟨k, by omega⟩
    rw [hk, mul_add, mul_one, pow_add, ← mul_assoc, pow_mul, hx, one_pow, mul_one]

end SymPlGH.Decision.Branch
