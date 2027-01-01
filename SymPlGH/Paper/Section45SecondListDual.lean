module

public import SymPlGH.Paper.StarTriangle

/-!
# A matrix that passes the check of the second list is a dual (Lemma 45.1(c))

Let `H` be a symmetric complex Hadamard matrix of order `m` with unit diagonal, `H Hᴴ = m I`.
The check of the lists of Lemma 45.1(c) includes the star–triangle relation of Lemma 16.4 for
the matrix `D` (`StarTriangleRel`). A matrix that satisfies it is a dual (`IsDual`): its row sums
are the traces of the slices, `√m`, and its column sums are `√m` by `S_a 𝟙 = √m e_a`
(equation (16.3)).

* `rowSum_of_starTriangleRel`: every row sum of `D` is `√m`.
* `colSum_of_starTriangleRel`: every column sum of `D` is `√m`.
* `isDual_of_starTriangleRel`: `D` is a dual of `H`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StarTriangle

open scoped BigOperators Matrix

variable {m : ℕ} {H D : Matrix (Fin m) (Fin m) ℂ}

theorem rowSum_of_starTriangleRel (hm : 0 < m) (hsymm : ∀ a b, H a b = H b a)
    (hdiag : ∀ a, H a a = 1)
    (hhad : H * Hᴴ = (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) (h : StarTriangleRel H D)
    (a : Fin m) : ∑ α, D a α = rootOrder m := by
  have hDD := h.conjTranspose_mul hm
  have hcol : ∀ α, ∑ a'', star (D a'' α) * D a'' α = (m : ℂ) := fun α => by
    have := congrFun (congrFun hDD α) α
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
  have hrow : ∑ a'', H a a'' * star (H a a'') = (m : ℂ) := by
    have := congrFun (congrFun hhad a) a
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
  have key : (m : ℂ) = (rootOrder m)⁻¹ * ((m : ℂ) * ∑ α, D a α) := by
    calc (m : ℂ) = ∑ a'', H a'' a * H a'' a'' * star (H a a'') := by
          rw [← hrow]
          exact Finset.sum_congr rfl fun a'' _ => by rw [hdiag, mul_one, hsymm]
      _ = ∑ a'', (rootOrder m)⁻¹ * ∑ α, star (D a'' α) * D a α * D a'' α :=
          Finset.sum_congr rfl fun a'' _ => h.2.2 a a'' a''
      _ = (rootOrder m)⁻¹ * ∑ α, D a α * ∑ a'', star (D a'' α) * D a'' α := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a'' _ => by ring
      _ = (rootOrder m)⁻¹ * ((m : ℂ) * ∑ α, D a α) := by
          simp only [hcol]
          congr 1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun α _ => by ring
  have hs := rootOrder_ne_zero hm
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have h2 : (m : ℂ) * ∑ α, D a α = (m : ℂ) * rootOrder m := by
    calc (m : ℂ) * ∑ α, D a α = rootOrder m * ((rootOrder m)⁻¹ * ((m : ℂ) * ∑ α, D a α)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
      _ = rootOrder m * m := by rw [← key]
      _ = (m : ℂ) * rootOrder m := mul_comm _ _
  exact mul_left_cancel₀ hm' h2

theorem colSum_of_starTriangleRel (hm : 0 < m) (hdiag : ∀ a, H a a = 1)
    (hhad : H * Hᴴ = (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) (h : StarTriangleRel H D)
    (α : Fin m) : ∑ a, D a α = rootOrder m := by
  have hDD := h.conjTranspose_mul hm
  have hDD' := h.2.1
  set c : Fin m → ℂ := fun β => ∑ a, D a β - rootOrder m with hcdef
  -- `D diag(c) Dᴴ = 0`
  have hzero : D * Matrix.diagonal c * Dᴴ = 0 := by
    ext a a''
    have hlhs : ∑ a', H a'' a * H a'' a' * star (H a a') =
        if a'' = a then (m : ℂ) else 0 := by
      have := congrFun (congrFun hhad a'') a
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
      have hfac : ∑ a', H a'' a * H a'' a' * star (H a a') =
          H a'' a * ∑ a', H a'' a' * star (H a a') := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hfac]
      split_ifs with he
      · subst he; rw [this, ite_eq_left rfl, hdiag]; ring
      · rw [this, ite_eq_right he, mul_zero]
    have hrhs : ∑ a', H a'' a * H a'' a' * star (H a a') =
        (rootOrder m)⁻¹ * ∑ β, star (D a'' β) * D a β * ∑ a', D a' β := by
      rw [Finset.sum_congr rfl fun a' _ => h.2.2 a a' a'', ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.mul_sum]
    have hDDa : ∑ β, D a β * star (D a'' β) = if a = a'' then (m : ℂ) else 0 := by
      have := congrFun (congrFun hDD' a) a''
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
    simp only [Matrix.mul_apply, Matrix.diagonal, Matrix.of_apply, Matrix.conjTranspose_apply,
      Matrix.zero_apply, hcdef]
    have hs := rootOrder_ne_zero hm
    have hsq := rootOrder_sq m
    have e1 := hlhs.symm.trans hrhs
    have hsplit : ∑ x, (∑ x_1, D a x_1 * (if x_1 = x then ∑ a', D a' x_1 - rootOrder m else 0)) *
        star (D a'' x) =
        ∑ β, star (D a'' β) * D a β * ∑ a', D a' β - rootOrder m * ∑ β, D a β * star (D a'' β) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.sum_eq_single β (fun b _ hb => by rw [ite_eq_right hb, mul_zero]) (by simp)]
      rw [ite_eq_left rfl]
      ring
    rw [hsplit, hDDa]
    by_cases he : a = a''
    · subst he
      rw [ite_eq_left rfl] at e1 ⊢
      have hX : ∑ β, star (D a β) * D a β * ∑ a', D a' β = rootOrder m * m := by
        rw [e1, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
      rw [hX]; ring
    · rw [ite_eq_right (Ne.symm he)] at e1
      rw [ite_eq_right he, mul_zero, sub_zero]
      have := e1.symm
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 (inv_ne_zero hs)
      · exact h0
  -- multiply by `Dᴴ` and `D`
  have hdiag0 : Matrix.diagonal c = 0 := by
    have e := congrArg (fun X => Dᴴ * X * D) hzero
    simp only [Matrix.mul_zero, Matrix.zero_mul] at e
    have : Dᴴ * (D * Matrix.diagonal c * Dᴴ) * D =
        (m : ℂ) • ((m : ℂ) • Matrix.diagonal c) := by
      rw [show Dᴴ * (D * Matrix.diagonal c * Dᴴ) * D = (Dᴴ * D) * Matrix.diagonal c * (Dᴴ * D) by
        simp only [Matrix.mul_assoc], hDD]
      simp
    rw [this] at e
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [smul_eq_zero, smul_eq_zero] at e
    rcases e with e | e | e
    · exact absurd e hm'
    · exact absurd e hm'
    · exact e
  have := congrFun (congrFun hdiag0 α) α
  simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply, hcdef] at this
  exact sub_eq_zero.1 this

/-- **A matrix that passes the check is a dual** (Lemma 45.1(c)): a matrix with the star–triangle
relation of a symmetric Hadamard matrix with unit diagonal has all row sums and all column sums
`√m`. -/
theorem isDual_of_starTriangleRel (hm : 0 < m) (hsymm : ∀ a b, H a b = H b a)
    (hdiag : ∀ a, H a a = 1)
    (hhad : H * Hᴴ = (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) (h : StarTriangleRel H D) :
    IsDual H D :=
  ⟨h, rowSum_of_starTriangleRel hm hsymm hdiag hhad h,
    colSum_of_starTriangleRel hm hdiag hhad h⟩

end SymPlGH.Paper.StarTriangle
