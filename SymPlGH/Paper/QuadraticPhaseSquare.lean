module

public import SymPlGH.Paper.QuadraticPhase

/-!
# Completing the square at odd order

On a subgroup `K` of odd order every element `u` has a unique half `u/2`, and a
quadratic phase `z` on `a₀ + K` is

  `z(a₀ + u) = z(a₀) · λ(u) · B(u/2, u)`

with `λ` a character of `K` and `B` the bicharacter of `z` (Lemma 10.7).
-/

@[expose] public section

namespace SymPlGH.Paper.QuadraticPhase

section Generic

variable {G : Type*} [AddCommGroup G]

/-- The algebra of completing the square: if `φ(x + y) = φ(x) φ(y) β(x, y)` for a
symmetric bicharacter `β` without zeros, and `h` is an additive halving map, then
`x ↦ φ(x) / β(h x, x)` is multiplicative. -/
theorem completeSquare_mul (φ : G → ℂ) (β : G → G → ℂ) (h : G → G)
    (hh : ∀ x, h x + h x = x) (hadd : ∀ x y, h (x + y) = h x + h y)
    (hφ : ∀ x y, φ (x + y) = φ x * φ y * β x y)
    (bl : ∀ x y w, β (x + y) w = β x w * β y w) (br : ∀ x y w, β x (y + w) = β x y * β x w)
    (comm : ∀ x y, β x y = β y x) (ne : ∀ x y, β x y ≠ 0) (x y : G) :
    φ (x + y) / β (h (x + y)) (x + y) = φ x / β (h x) x * (φ y / β (h y) y) := by
  have e1 : β (h (x + y)) (x + y) = β (h x) x * β (h x) y * (β (h y) x * β (h y) y) := by
    rw [hadd, bl, br, br]
  have a1 : β (h x + h x) y = β (h x) y * β (h x) y := bl _ _ _
  rw [hh x] at a1
  have a2 : β (h x) (h y + h y) = β (h x) (h y) * β (h x) (h y) := br _ _ _
  rw [hh y] at a2
  have a3 : β (h y) (h x + h x) = β (h y) (h x) * β (h y) (h x) := br _ _ _
  rw [hh x, comm (h y) (h x)] at a3
  have e2 : β (h x) y * β (h y) x = β x y := by rw [a1, a3, ← a2]
  have hx := ne (h x) x
  have hy := ne (h y) y
  have hxy := ne x y
  rw [e1, hφ]
  have e3 : β (h x) x * β (h x) y * (β (h y) x * β (h y) y) =
      β (h x) x * β (h y) y * (β (h x) y * β (h y) x) := by ring
  rw [e3, e2]
  field_simp

end Generic

variable {A : Type*} [AddCommGroup A] {K : AddSubgroup A} {a₀ : A} {z : A → ℂ}

/-- The half of an element of a subgroup of odd order. -/
noncomputable def half (K : AddSubgroup A) (u : K) : K := ((Nat.card K + 1) / 2) • u

theorem half_add_half (hodd : Odd (Nat.card K)) (u : K) : half K u + half K u = u := by
  unfold half
  rw [← two_nsmul, smul_smul]
  have h : 2 * ((Nat.card K + 1) / 2) = Nat.card K + 1 := by
    obtain ⟨k, hk⟩ := hodd
    omega
  rw [h, add_smul, card_nsmul_eq_zero', zero_add, one_smul]

theorem half_add (u v : K) : half K (u + v) = half K u + half K v := by
  unfold half; rw [smul_add]

/-- **Completing the square at odd order.** A quadratic phase on a coset of a
subgroup of odd order is a constant, times a character of the subgroup, times
`B(u/2, u)`. -/
theorem exists_char_completeSquare (hz : IsQuadraticPhase K a₀ z) (hodd : Odd (Nat.card K)) :
    ∃ χ : AddChar K ℂ, ∀ u : K,
      z (a₀ + u) = z a₀ * χ u * bichar z a₀ (half K u : A) u := by
  have hn := hz.norm_one
  have h0 := ne_zero_base hn
  let φ : K → ℂ := fun u => z (a₀ + u) / z a₀
  let β : K → K → ℂ := fun x y => bichar z a₀ x y
  have ne : ∀ x y : K, β x y ≠ 0 := fun x y => bichar_ne_zero hn x.2 y.2
  have bl : ∀ x y w : K, β (x + y) w = β x w * β y w :=
    fun x y w => by simp only [β, AddSubgroup.coe_add]; exact hz.bicharLeft _ x.2 _ y.2 _ w.2
  have br : ∀ x y w : K, β x (y + w) = β x y * β x w :=
    fun x y w => by simp only [β, AddSubgroup.coe_add]; exact hz.bichar_add_right x.2 y.2 w.2
  have comm : ∀ x y : K, β x y = β y x := fun x y => bichar_comm _ _
  have hφ : ∀ x y : K, φ (x + y) = φ x * φ y * β x y := by
    intro x y
    have hx := ne_zero_of_norm hn x.2
    have hy := ne_zero_of_norm hn y.2
    simp only [φ, β, bichar, secondDiff, AddSubgroup.coe_add, ← add_assoc]
    field_simp
  let lam : K → ℂ := fun u => φ u / β (half K u) u
  have hmul : ∀ x y, lam (x + y) = lam x * lam y := completeSquare_mul φ β (half K)
    (half_add_half hodd) half_add hφ bl br comm ne
  have hlam0 : lam 0 ≠ 0 := by
    simp only [lam, φ]
    exact div_ne_zero (div_ne_zero (ne_zero_of_norm hn K.zero_mem) h0) (ne _ _)
  have hzero : lam 0 = 1 := by
    have e := hmul 0 0
    rw [add_zero] at e
    have : lam 0 * (lam 0 - 1) = 0 := by rw [mul_sub, ← e]; ring
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hlam0
    · exact sub_eq_zero.mp h
  refine ⟨{ toFun := lam, map_zero_eq_one' := hzero, map_add_eq_mul' := hmul }, fun u => ?_⟩
  show z (a₀ + u) = z a₀ * (φ u / β (half K u) u) * bichar z a₀ (half K u : A) u
  have hb := ne (half K u) u
  simp only [φ, β] at hb ⊢
  field_simp

end SymPlGH.Paper.QuadraticPhase
