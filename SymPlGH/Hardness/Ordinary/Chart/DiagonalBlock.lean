module

public import SymPlGH.Hardness.Ordinary.Chart.CubeTest

/-!
# The diagonal blocks of the middle matrix

See Section 35. A symmetric complex Hadamard
matrix `C` of diagonal one on `[s] × F₂^e` of the factor form
`C(X, Y) = α(X) β(Y) A(p, r) B(x, y)` (unit phases, `B` graded) is
`C = D_κ (V ⊗ G) D_κ` with a sign `κ`, `V(p, r) = C((p, 0), (r, 0))` symmetric
complex Hadamard of diagonal one and `G(x, y) = C((p₀, x), (p₀, y))` symmetric
complex Hadamard of diagonal one and graded.

Route. Put `κ(X) = α(X) α(Z₀) / (α(p, 0) α(p₀, x))` and `λ` likewise with `β`,
`Z₀ = (p₀, 0)`. The factor form gives `C(X, Y) = κ(X) λ(Y) V(p, r) G(x, y)`;
symmetry of `C`, `V` and `G` with `κ(Z₀) = λ(Z₀) = 1` gives `κ = λ`, and the
diagonal gives `κ² = 1`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Hardness.Ordinary
open scoped BigOperators Matrix ComplexConjugate

variable {s e : ℕ}

/-- A unimodular complex number is nonzero. -/
theorem ne_zero_of_unimod {z : ℂ} (h : star z * z = 1) : z ≠ 0 := by
  rintro rfl; simp at h

/-- **(for Lemma 35.6)**. -/
theorem diagonal_block (C : Matrix (Fin s × Cube e) (Fin s × Cube e) ℂ) (p₀ : Fin s)
    (unimod : ∀ X Y, star (C X Y) * C X Y = 1)
    (hadamard : C * Cᴴ = ((s * 2 ^ e : ℕ) : ℂ) • 1)
    (symm : ∀ X Y, C Y X = C X Y) (diag : ∀ X, C X X = 1)
    (α β : Fin s × Cube e → ℂ) (A : Matrix (Fin s) (Fin s) ℂ) (B : Matrix (Cube e) (Cube e) ℂ)
    (hα : ∀ X, star (α X) * α X = 1) (hβ : ∀ X, star (β X) * β X = 1)
    (hA : ∀ p r, star (A p r) * A p r = 1) (hB : ∀ x y, star (B x y) * B x y = 1)
    (graded : IsGraded B)
    (factor : ∀ X Y, C X Y = α X * β Y * A X.1 Y.1 * B X.2 Y.2) :
    ∃ κ : Fin s × Cube e → ℂ, (∀ X, κ X = 1 ∨ κ X = -1) ∧
      (∀ X Y, C X Y = κ X * κ Y * C (X.1, 0) (Y.1, 0) * C (p₀, X.2) (p₀, Y.2)) ∧
      (∀ p r, ∑ q, C (p, 0) (q, 0) * star (C (r, 0) (q, 0)) = if p = r then (s : ℂ) else 0) ∧
      (∀ x x', x ≠ x' → ∑ y, C (p₀, x) (p₀, y) * star (C (p₀, x') (p₀, y)) = 0) ∧
      IsGraded (fun x y => C (p₀, x) (p₀, y)) := by
  set Z₀ : Fin s × Cube e := (p₀, 0)
  set κ : Fin s × Cube e → ℂ := fun X => α X * α Z₀ / (α (X.1, 0) * α (p₀, X.2))
  set lam : Fin s × Cube e → ℂ := fun X => β X * β Z₀ / (β (X.1, 0) * β (p₀, X.2))
  have nα := fun X => ne_zero_of_unimod (hα X)
  have nβ := fun X => ne_zero_of_unimod (hβ X)
  have nA := fun p r => ne_zero_of_unimod (hA p r)
  have nB := fun x y => ne_zero_of_unimod (hB x y)
  have nC := fun X Y => ne_zero_of_unimod (unimod X Y)
  have hZ : α Z₀ * β Z₀ * A p₀ p₀ * B 0 0 = 1 := by rw [← factor]; exact diag Z₀
  have split : ∀ X Y, C X Y = κ X * lam Y * C (X.1, 0) (Y.1, 0) * C (p₀, X.2) (p₀, Y.2) := by
    intro X Y
    have hD : α (X.1, 0) * α (p₀, X.2) * (β (Y.1, 0) * β (p₀, Y.2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (nα _) (nα _)) (mul_ne_zero (nβ _) (nβ _))
    have hkl : κ X * lam Y = (α X * α Z₀ * (β Y * β Z₀)) /
        (α (X.1, 0) * α (p₀, X.2) * (β (Y.1, 0) * β (p₀, Y.2))) := by
      simp only [κ, lam]; rw [div_mul_div_comm]
    rw [hkl, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hD, factor X Y,
      factor (X.1, 0) (Y.1, 0), factor (p₀, X.2) (p₀, Y.2)]
    linear_combination (-(α X * β Y * A X.1 Y.1 * B X.2 Y.2 *
      (α (X.1, 0) * α (p₀, X.2) * (β (Y.1, 0) * β (p₀, Y.2))))) * hZ
  have κZ : κ Z₀ = 1 := by
    show α Z₀ * α Z₀ / (α Z₀ * α Z₀) = 1
    exact div_self (mul_ne_zero (nα _) (nα _))
  have lamZ : lam Z₀ = 1 := by
    show β Z₀ * β Z₀ / (β Z₀ * β Z₀) = 1
    exact div_self (mul_ne_zero (nβ _) (nβ _))
  have hκl : ∀ X, lam X = κ X := by
    intro X
    have h1 := split X Z₀
    have h2 := split Z₀ X
    rw [symm] at h2
    rw [h2, κZ, lamZ] at h1
    have hV : C (X.1, 0) (Z₀.1, 0) ≠ 0 := nC _ _
    have hG : C (p₀, X.2) (p₀, Z₀.2) ≠ 0 := nC _ _
    have hsV : C (Z₀.1, 0) (X.1, 0) = C (X.1, 0) (Z₀.1, 0) := symm _ _
    have hsG : C (p₀, Z₀.2) (p₀, X.2) = C (p₀, X.2) (p₀, Z₀.2) := symm _ _
    rw [hsV, hsG] at h1
    have := mul_right_cancel₀ (mul_ne_zero hV hG) (by linear_combination h1 :
      lam X * (C (X.1, 0) (Z₀.1, 0) * C (p₀, X.2) (p₀, Z₀.2)) =
        κ X * (C (X.1, 0) (Z₀.1, 0) * C (p₀, X.2) (p₀, Z₀.2)))
    exact this
  have split' : ∀ X Y, C X Y = κ X * κ Y * C (X.1, 0) (Y.1, 0) * C (p₀, X.2) (p₀, Y.2) := by
    intro X Y; rw [split, hκl]
  have hκ2 : ∀ X, κ X * κ X = 1 := by
    intro X
    have h := split' X X
    rw [diag, diag, diag] at h
    linear_combination -h
  have hκsign : ∀ X, κ X = 1 ∨ κ X = -1 := by
    intro X
    have : (κ X - 1) * (κ X + 1) = 0 := by linear_combination hκ2 X
    rcases mul_eq_zero.mp this with h | h
    · left; linear_combination h
    · right; linear_combination h
  -- the Hadamard sums through the tensor form
  have hsum : ∀ X X', ∑ Y, C X Y * star (C X' Y) = κ X * κ X' *
      (∑ q, C (X.1, 0) (q, 0) * star (C (X'.1, 0) (q, 0))) *
      (∑ y, C (p₀, X.2) (p₀, y) * star (C (p₀, X'.2) (p₀, y))) := by
    intro X X'
    have hκstar : ∀ Y, star (κ Y) = κ Y := by
      intro Y; rcases hκsign Y with h | h <;> rw [h] <;> simp
    rw [Fintype.sum_prod_type, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have e1 := split' X (q, y)
    have e2 := split' X' (q, y)
    simp only at e1 e2
    rw [e1, e2, star_mul', star_mul', star_mul', hκstar, hκstar]
    linear_combination (κ X * κ X' * C (X.1, 0) (q, 0) * C (p₀, X.2) (p₀, y) *
      star (C (X'.1, 0) (q, 0)) * star (C (p₀, X'.2) (p₀, y))) * hκ2 (q, y)
  have hent : ∀ X X', ∑ Y, C X Y * star (C X' Y) = if X = X' then ((s * 2 ^ e : ℕ) : ℂ) else 0 := by
    intro X X'
    have := congrFun (congrFun hadamard X) X'
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hGG : ∀ x, ∑ y, C (p₀, x) (p₀, y) * star (C (p₀, x) (p₀, y)) = (2 : ℂ) ^ e := by
    intro x
    have : ∀ y, C (p₀, x) (p₀, y) * star (C (p₀, x) (p₀, y)) = 1 := fun y => by
      rw [mul_comm]; exact unimod _ _
    rw [Finset.sum_congr rfl fun y _ => this y]; simp
  have h_vv : ∀ p, ∑ q, C (p, 0) (q, 0) * star (C (p, 0) (q, 0)) = (s : ℂ) := by
    intro p
    have : ∀ q, C (p, 0) (q, 0) * star (C (p, 0) (q, 0)) = 1 := fun q => by
      rw [mul_comm]; exact unimod _ _
    rw [Finset.sum_congr rfl fun q _ => this q]; simp
  refine ⟨κ, hκsign, split', fun p r => ?_, fun x x' hxx => ?_, fun x x' v hv => ?_⟩
  · have h := hsum (p, 0) (r, 0)
    rw [hent, hGG] at h
    simp only at h
    have hκp := hκ2 (p, 0)
    have hκr := hκ2 (r, 0)
    by_cases hpr : p = r
    · subst hpr; rw [ite_eq_left rfl]; exact h_vv p
    · rw [ite_eq_right hpr]
      rw [ite_eq_right (fun h => hpr (congrArg Prod.fst h))] at h
      have h2 : (2 : ℂ) ^ e ≠ 0 := two_pow_ne_zero
      have hk : κ (p, 0) * κ (r, 0) ≠ 0 := by
        intro h0; rcases mul_eq_zero.mp h0 with h0 | h0
        · rw [h0] at hκp; simp at hκp
        · rw [h0] at hκr; simp at hκr
      rcases mul_eq_zero.mp h.symm with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact absurd h hk
        · exact h
      · exact absurd h h2
  · have h := hsum (p₀, x) (p₀, x')
    rw [hent, h_vv, ite_eq_right (fun h => hxx (congrArg Prod.snd h))] at h
    have hκp := hκ2 (p₀, x)
    have hκr := hκ2 (p₀, x')
    have hk : κ (p₀, x) * κ (p₀, x') * (s : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
      · intro h0; rw [h0] at hκp; simp at hκp
      · intro h0; rw [h0] at hκr; simp at hκr
      · exact_mod_cast (Fin.pos p₀).ne'
    exact (mul_eq_zero.mp h.symm).resolve_left hk
  · have hf : (fun y => C (p₀, x) (p₀, y) * star (C (p₀, x') (p₀, y))) =
        fun y => (α (p₀, x) * star (α (p₀, x')) * (A p₀ p₀ * star (A p₀ p₀))) *
          (B x y * star (B x' y)) := by
      funext y
      rw [factor, factor]
      simp only [star_mul']
      have hb : β (p₀, y) * star (β (p₀, y)) = 1 := by rw [mul_comm]; exact hβ _
      linear_combination (α (p₀, x) * star (α (p₀, x')) * A p₀ p₀ * star (A p₀ p₀) * B x y *
        star (B x' y)) * hb
    rw [hf, wcoef_smul, graded x x' v hv, mul_zero]

end SymPlGH.Hardness.Ordinary.Chart
