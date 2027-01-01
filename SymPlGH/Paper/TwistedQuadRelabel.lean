module

public import SymPlGH.Paper.TwistedQuad

/-!
# The relabelling of `Q_g` at degree three, and the star–triangle relation

**Relabelling.** Let `c(k) = ∑_T t_T ∏_{i ∈ T} k_i` be a cubic form (the sum over the sets `T`
of three coordinates) and `∇c` its vector of formal partial derivatives. Since `c` is
multilinear of degree three, `c(k + l) = c(k) + c(l) + ∇c(k)·l + ∇c(l)·k` and `∇c(k)·k = c(k)`
over `𝔽₂`. So the relabelling `π(a, k) = (a + ∇c(k), k)` of the colours carries `Q_g` to
`Q_(g - c)`.

**Star–triangle.** Summing over the first half `w` of a colour `(w, m)`,
`∑_z Q_g(x₁, z) Q_g(x₂, z) Q_g(x₃, z)` keeps only `m = k₁ + k₂ + k₃`, and there the exponent is
that of `Q_g(x₁, x₂) Q_g(x₂, x₃) Q_g(x₁, x₃)`: the star is `2^r` times the triangle, for every `g`.
-/

@[expose] public section

namespace SymPlGH.Paper

open Finset TwistedQuad

namespace TwistedQuad

variable {r : ℕ}

/-- The sets of three coordinates. -/
def threeSets (r : ℕ) : Finset (Finset (Fin r)) := univ.filter fun T => T.card = 3

/-- The cubic form `c(k) = ∑_T t_T ∏_{i ∈ T} k_i`, summed over the sets `T` of three
coordinates. -/
def cubicForm (t : Finset (Fin r) → ZMod 2) (k : Fin r → ZMod 2) : ZMod 2 :=
  ∑ T ∈ threeSets r, t T * ∏ i ∈ T, k i

/-- The formal partial derivatives of the cubic form: `(∇c(k))_p = ∑_{T ∋ p} t_T ∏_{i ∈ T - p} k_i`.
-/
def cubicGrad (t : Finset (Fin r) → ZMod 2) (k : Fin r → ZMod 2) : Fin r → ZMod 2 :=
  fun p => ∑ T ∈ threeSets r, t T * if p ∈ T then ∏ i ∈ T.erase p, k i else 0

/-- **The relabelling at degree three**: `π(a, k) = (a + ∇c(k), k)`, an involution of the
colours. -/
def cubicRelabel (t : Finset (Fin r) → ZMod 2) : Col r ≃ Col r where
  toFun x := (x.1 + cubicGrad t x.2, x.2)
  invFun x := (x.1 + cubicGrad t x.2, x.2)
  left_inv x := by
    ext i
    · simp only [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · rfl
  right_inv x := by
    ext i
    · simp only [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · rfl

theorem cubicGrad_dotProduct (t : Finset (Fin r) → ZMod 2) (k v : Fin r → ZMod 2) :
    cubicGrad t k ⬝ᵥ v = ∑ T ∈ threeSets r, t T * ∑ p ∈ T, v p * ∏ i ∈ T.erase p, k i := by
  simp only [dotProduct, cubicGrad, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not univ (· ∈ T)]
  have h0 : ∑ p ∈ univ.filter (fun p => p ∉ T),
      t T * (if p ∈ T then ∏ i ∈ T.erase p, k i else 0) * v p = 0 :=
    sum_eq_zero fun p hp => by rw [ite_eq_right (mem_filter.mp hp).2]; ring
  rw [h0, add_zero, Finset.filter_mem_eq_inter, univ_inter]
  refine sum_congr rfl fun p hp => ?_
  rw [ite_eq_left hp]
  ring

/-- The expansion of one cubic monomial at a sum. -/
theorem cubic_monomial_add {T : Finset (Fin r)} (hT : T.card = 3) (k l : Fin r → ZMod 2) :
    (∑ p ∈ T, (k p + l p) * ∏ i ∈ T.erase p, k i) + (∑ p ∈ T, (k p + l p) * ∏ i ∈ T.erase p, l i) =
      ∏ i ∈ T, (k i + l i) := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT
  have hb : b ∉ ({c} : Finset (Fin r)) := by simpa using hbc
  have ha : a ∉ ({b, c} : Finset (Fin r)) := by simp [hab, hac]
  have e1 : ({a, b, c} : Finset (Fin r)).erase a = {b, c} := by
    rw [erase_insert ha]
  have e2 : ({a, b, c} : Finset (Fin r)).erase b = {a, c} := by
    ext x; simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h, h' | h' | h'⟩ <;> simp_all
    · rintro (h | h) <;> subst h <;> simp_all [eq_comm]
  have e3 : ({a, b, c} : Finset (Fin r)).erase c = {a, b} := by
    ext x; simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h, h' | h' | h'⟩ <;> simp_all
    · rintro (h | h) <;> subst h <;> simp_all [eq_comm]
  have hac' : a ∉ ({c} : Finset (Fin r)) := by simpa using hac
  have hab' : a ∉ ({b} : Finset (Fin r)) := by simpa using hab
  rw [sum_insert ha, sum_insert hb, sum_singleton, sum_insert ha, sum_insert hb, sum_singleton,
    e1, e2, e3]
  simp only [prod_insert ha, prod_insert hb, prod_insert hac', prod_insert hab', prod_singleton]
  ring_nf
  reduce_mod_char

/-- `(∇c(k) + ∇c(l))·(k + l) = c(k + l)` over `𝔽₂`. -/
theorem cubicGrad_add_dotProduct (t : Finset (Fin r) → ZMod 2) (k l : Fin r → ZMod 2) :
    (cubicGrad t k + cubicGrad t l) ⬝ᵥ (k + l) = cubicForm t (k + l) := by
  rw [add_dotProduct, cubicGrad_dotProduct, cubicGrad_dotProduct, ← sum_add_distrib, cubicForm]
  refine sum_congr rfl fun T hT => ?_
  rw [← mul_add]
  congr 1
  simp only [Pi.add_apply]
  exact cubic_monomial_add (mem_filter.mp hT).2 k l

end TwistedQuad

/-- **The relabelling at degree three.** For a cubic form `c` with coefficients `t`, the
relabelling `π(a, k) = (a + ∇c(k), k)` carries `Q_g` to `Q_(g - c)`:
`Q_g(π x, π y) = Q_(g - c)(x, y)`. -/
theorem twistedQuad_cubicRelabel {r : ℕ} (g : (Fin r → ZMod 2) → ZMod 2)
    (t : Finset (Fin r) → ZMod 2) (x y : Col r) :
    twistedQuad r g (cubicRelabel t x) (cubicRelabel t y) =
      twistedQuad r (g - cubicForm t) x y := by
  rw [twistedQuad_apply, twistedQuad_apply]
  congr 1
  simp only [entryExp, cubicRelabel, Equiv.coe_fn_mk, Pi.sub_apply]
  have h : x.1 + cubicGrad t x.2 + (y.1 + cubicGrad t y.2) =
      (x.1 + y.1) + (cubicGrad t x.2 + cubicGrad t y.2) := by abel
  rw [h, add_dotProduct, cubicGrad_add_dotProduct]
  ring_nf
  reduce_mod_char

/-! ### The star–triangle relation -/

theorem TwistedQuad.add_eq_zero_iff_vec {r : ℕ} (u m : Fin r → ZMod 2) : u + m = 0 ↔ m = u := by
  constructor
  · intro h
    funext i
    have := congrFun h i
    revert this; simp only [Pi.add_apply, Pi.zero_apply]
    generalize u i = a; generalize m i = b; revert a b; decide
  · rintro rfl
    funext i
    simp only [Pi.add_apply, Pi.zero_apply]
    exact CharTwo.add_self_eq_zero _

/-- **The star–triangle relation for `Q_g`**, for every `g`:
`∑_z Q_g(x₁, z) Q_g(x₂, z) Q_g(x₃, z) = 2^r Q_g(x₁, x₂) Q_g(x₂, x₃) Q_g(x₁, x₃)`. -/
theorem twistedQuad_starTriangle {r : ℕ} (g : (Fin r → ZMod 2) → ZMod 2) (x₁ x₂ x₃ : Col r) :
    ∑ z, twistedQuad r g x₁ z * twistedQuad r g x₂ z * twistedQuad r g x₃ z =
      2 ^ r * (twistedQuad r g x₁ x₂ * twistedQuad r g x₂ x₃ * twistedQuad r g x₁ x₃) := by
  classical
  obtain ⟨a₁, k₁⟩ := x₁
  obtain ⟨a₂, k₂⟩ := x₂
  obtain ⟨a₃, k₃⟩ := x₃
  set R : (Fin r → ZMod 2) → ZMod 2 := fun m => a₁ ⬝ᵥ (k₁ + m) + a₂ ⬝ᵥ (k₂ + m) + a₃ ⬝ᵥ (k₃ + m) +
    g (k₁ + m) + g (k₂ + m) + g (k₃ + m) with hR
  have hz : ∀ w m : Fin r → ZMod 2, twistedQuad r g (a₁, k₁) (w, m) * twistedQuad r g
    (a₂, k₂) (w, m) *
      twistedQuad r g (a₃, k₃) (w, m) = bitSign (w ⬝ᵥ (k₁ + k₂ + k₃ + m)) * bitSign (R m) := by
    intro w m
    simp only [twistedQuad_apply, ← bitSign_add]
    congr 1
    simp only [entryExp, hR, add_dotProduct, dotProduct_add]
    ring_nf
    reduce_mod_char
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [hz, ← Finset.sum_mul, sum_sign_dotProduct, add_eq_zero_iff_vec, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' univ (k₁ + k₂ + k₃), ite_eq_left (mem_univ _)]
  congr 1
  simp only [twistedQuad_apply, ← bitSign_add]
  congr 1
  have e1 : k₁ + (k₁ + k₂ + k₃) = k₂ + k₃ := by
    funext i; simp only [Pi.add_apply]; ring_nf; reduce_mod_char
  have e2 : k₂ + (k₁ + k₂ + k₃) = k₁ + k₃ := by
    funext i; simp only [Pi.add_apply]; ring_nf; reduce_mod_char
  have e3 : k₃ + (k₁ + k₂ + k₃) = k₁ + k₂ := by
    funext i; simp only [Pi.add_apply]; ring_nf; reduce_mod_char
  simp only [hR, e1, e2, e3, entryExp, add_dotProduct, dotProduct_add]
  ring_nf

end SymPlGH.Paper
