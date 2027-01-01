module

public import SymPlGH.Evaluation.Odd.Structure.OpenedAlgebra

/-!
# The inverse passage laws (Lemma 13.19)

Lemma 13.19: the inverse product law identifies, through `c_Y`, this action with ordinary right multiplication in
`Y ⊗ K_b`. The odd record datum states the product law of a passage
`c : K ⊗ Y → Y ⊗ K` in the forward form `c(m ⊗ I) = (I ⊗ m)(c ⊗ I)(I ⊗ c)` and the naturality of `c`
for a coupon `μ : Y ⊗ Y → Y` as `c(I ⊗ μ) = (μ ⊗ I)(I ⊗ c)(c ⊗ I)`. For a two-sided inverse `c'`,
these give the inverse forms `c'(I ⊗ m) = (m ⊗ I)(I ⊗ c')(c' ⊗ I)` (`inverse_productLaw`) and
`c'(μ ⊗ I) = (I ⊗ μ)(c' ⊗ I)(I ⊗ c')` (`inverse_couponLaw`), the inputs of `openedMul_assoc`.

Each is proved by applying `c` to the right side: the forward law and `c c' = 1` reduce it to the
left side applied with `c`, and `c' c = 1` removes `c`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Structure

open Finset Matrix

variable {𝕜 : Type} [CommRing 𝕜] {G Y : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]

/-- **The inverse product law** (Lemma 13.19). -/
theorem inverse_productLaw (m : Matrix G (G × G) 𝕜) (c : Matrix (Y × G) (G × Y) 𝕜)
    (c' : Matrix (G × Y) (Y × G) 𝕜) (left : c' * c = 1) (right : c * c' = 1)
    (passMul : ∀ y' v x y'' y, ∑ t, c (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c (y₁, s) (y'', y) * c (y', t) (x, y₁) * m v (t, s))
    (t : G) (y₅ y : Y) (b s₄ : G) :
    ∑ u, c' (t, y₅) (y, u) * m u (b, s₄) =
      ∑ s, ∑ s₂, ∑ y', m t (s, s₂) * c' (s, y') (y, b) * c' (s₂, y₅) (y', s₄) := by
  let T : Matrix (G × Y) (Y × (G × G)) 𝕜 := Matrix.of fun p q =>
    ∑ s, ∑ s₂, ∑ y', m p.1 (s, s₂) * c' (s, y') (q.1, q.2.1) * c' (s₂, p.2) (y', q.2.2)
  let IM : Matrix (Y × G) (Y × (G × G)) 𝕜 := Matrix.of fun p q =>
    (if p.1 = q.1 then 1 else 0) * m p.2 q.2
  have cc : ∀ a a' d d', ∑ s₂, ∑ x₁, c (a, a') (s₂, x₁) * c' (s₂, x₁) (d, d') =
      if a = d then (if a' = d' then 1 else 0) else 0 := by
    intro a a' d d'
    have h := congrFun (congrFun right (a, a')) (d, d')
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] at h
    rw [h]
    by_cases h₁ : a = d <;> by_cases h₂ : a' = d' <;> simp [h₁, h₂]
  have cT : c * T = IM := by
    ext ⟨y₀, v⟩ ⟨y, b, s₄⟩
    simp only [T, IM, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
    calc
      _ = ∑ s, ∑ s₂, ∑ y', ∑ x₁, c' (s, y') (y, b) * c' (s₂, x₁) (y', s₄) *
          ∑ x, c (y₀, v) (x, x₁) * m x (s, s₂) := by
        simp only [Finset.mul_sum, ← Fintype.sum_prod_type']
        exact Fintype.sum_equiv ⟨fun x => (x.2.2.1, x.2.2.2.1, x.2.2.2.2, x.2.1, x.1),
          fun z => (z.2.2.2.2, z.2.2.2.1, z.1, z.2.1, z.2.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
          (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
      _ = ∑ s, ∑ s₂, ∑ y', ∑ x₁, c' (s, y') (y, b) * c' (s₂, x₁) (y', s₄) *
          ∑ y₁, ∑ s', ∑ t', c (y₁, s') (s₂, x₁) * c (y₀, t') (s, y₁) * m v (t', s') := by
        simp only [passMul]
      _ = ∑ s, ∑ y', ∑ t', ∑ s', ∑ y₁, c' (s, y') (y, b) * c (y₀, t') (s, y₁) * m v (t', s') *
          ∑ s₂, ∑ x₁, c (y₁, s') (s₂, x₁) * c' (s₂, x₁) (y', s₄) := by
        simp only [Finset.mul_sum, ← Fintype.sum_prod_type']
        exact Fintype.sum_equiv ⟨fun x => (x.1, x.2.2.1, x.2.2.2.2.2.2, x.2.2.2.2.2.1, x.2.2.2.2.1, x.2.1,
            x.2.2.2.1),
          fun z => (z.1, z.2.2.2.2.2.1, z.2.1, z.2.2.2.2.2.2, z.2.2.2.2.1, z.2.2.2.1, z.2.2.1),
          fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
      _ = ∑ s, ∑ y', ∑ t', c' (s, y') (y, b) * c (y₀, t') (s, y') * m v (t', s₄) := by
        simp only [cc, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      _ = ∑ t', m v (t', s₄) * ∑ s, ∑ y', c (y₀, t') (s, y') * c' (s, y') (y, b) := by
        simp only [Finset.mul_sum, ← Fintype.sum_prod_type']
        exact Fintype.sum_equiv ⟨fun x => (x.2.2, x.1, x.2.1), fun z => (z.2.1, z.2.2, z.1),
          fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
      _ = _ := by
        simp only [cc, mul_ite, mul_one, mul_zero]
        by_cases h : y₀ = y <;> simp [h]
  have T_eq : T = c' * IM := by rw [← cT, ← Matrix.mul_assoc, left, Matrix.one_mul]
  have e := congrFun (congrFun T_eq (t, y₅)) (y, b, s₄)
  simp only [T, IM, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type] at e
  rw [e, Finset.sum_comm]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The inverse unit law**: `c(1 ⊗ y) = y ⊗ 1` gives `c'(y ⊗ 1) = 1 ⊗ y`. -/
theorem inverse_unitLaw (e : G → 𝕜) (c : Matrix (Y × G) (G × Y) 𝕜) (c' : Matrix (G × Y) (Y × G) 𝕜)
    (left : c' * c = 1)
    (passUnit : ∀ y' v y, ∑ u, e u * c (y', v) (u, y) = if y' = y then e v else 0)
    (s : G) (y' y : Y) : ∑ b, c' (s, y') (y, b) * e b = if y' = y then e s else 0 := by
  let w : G × Y → 𝕜 := fun q => e q.1 * (if q.2 = y then 1 else 0)
  let w₂ : Y × G → 𝕜 := fun p => (if p.1 = y then 1 else 0) * e p.2
  have forward : c *ᵥ w = w₂ := by
    funext p
    obtain ⟨y₀, v⟩ := p
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, w, w₂, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hu := passUnit y₀ v y
    rw [show (if y₀ = y then (1 : 𝕜) else 0) * e v = if y₀ = y then e v else 0 by
      split_ifs <;> simp, ← hu]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have back : c' *ᵥ w₂ = w := by rw [← forward, Matrix.mulVec_mulVec, left, Matrix.one_mulVec]
  have h := congrFun back (s, y')
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, w, w₂, ite_mul, one_mul, zero_mul] at h
  rw [Finset.sum_comm] at h
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [h]
  by_cases h' : y' = y <;> simp [h']

end SymPlGH.Evaluation.Odd.Structure
