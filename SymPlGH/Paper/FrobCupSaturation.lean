module

public import SymPlGH.Evaluation.Odd.Codes.FrobCommLiteral

/-!
# A vector of norm `√dim` whose compression through an isometry is the cup is the image of the cup

Lemma 15.68 (the Gram of the pairs of loops), Lemma 13.19.

Let `K` be a code on its whole space with cup `B = m^* η`, and `W` an isometry into a space `Z`. For a vector `A` of
`Z` with `A^* A = dim K` and `W^* A = B`, one has `A = W B` (`FrobCode.eq_isometry_mul_cup`). With `B'` the cup read
with its two legs exchanged, the snake gives `B'^* B = dim K`, so
`(A - W B)^* (A - W B) + (A - W B')^* (A - W B') = 0`.

Let `ŵ` be matrices indexed by the coordinates of a product `m` with `ŵ_a ŵ_b = Σ_z m(z; a, b) ŵ_z`, `Σ_z ŵ_z = 1`,
orthogonal of a common squared norm `κ`, and let `V = Σ_z conj m(z; ·, ·)` be unitary and symmetric. Then the cup
carries each `ŵ_a` to its adjoint: `Σ_x V(x, a) ŵ_x = ŵ_a^*` (`hat_adjoint_eq_sum_cup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix
open scoped ComplexOrder

section Columns

variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- Two columns whose Grams add up to zero vanish. -/
theorem eq_zero_of_add_gram_eq_zero (D₀ D₁ : Matrix Z Unit ℂ) (h : D₀ᴴ * D₀ + D₁ᴴ * D₁ = 0) : D₀ = 0 := by
  set F : Matrix (Z ⊕ Z) Unit ℂ := Matrix.of fun i u => Sum.elim (fun z => D₀ z u) (fun z => D₁ z u) i with hF
  have hG : Fᴴ * F = D₀ᴴ * D₀ + D₁ᴴ * D₁ := by
    ext u u'
    simp only [hF, Matrix.mul_apply, Matrix.add_apply, Fintype.sum_sum_type, Matrix.conjTranspose_apply,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
  have h0 : F = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp (hG.trans h)
  ext z u
  have := congrFun (congrFun h0 (Sum.inl z)) u
  simpa [hF] using this

end Columns

namespace FrobCode

variable (K : FrobCode)

/-- **A vector of norm `√dim` compressed by an isometry onto the cup is the image of the cup**: for `W^* W = 1`,
`A^* A = dim K` and `W^* A = m^* η`, `A = W m^* η`. -/
theorem eq_isometry_mul_cup (hP : K.P = 1) {Z : Type} [Fintype Z] [DecidableEq Z]
    (W : Matrix Z (K.H × K.H) ℂ) (hW : Wᴴ * W = 1) (A : Matrix Z Unit ℂ)
    (hA : Aᴴ * A = (Fintype.card K.H : ℂ) • 1) (hB : Wᴴ * A = K.mᴴ * K.η) :
    A = W * (K.mᴴ * K.η) := by
  set B := K.mᴴ * K.η with hBdef
  set B' : Matrix (K.H × K.H) Unit ℂ := B.submatrix Prod.swap id with hB'
  have hBe : ∀ p i, B (p, i) () = K.cup p i := fun _ _ => rfl
  have h1 : B'ᴴ * B = (Fintype.card K.H : ℂ) • 1 := by
    ext u u'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [hB', Matrix.conjTranspose_apply, Matrix.submatrix_apply, Prod.swap_prod_mk, id, hBe,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    have e : ∀ p, ∑ i, star (K.cup i p) * K.cup p i = 1 := fun p => by
      have k := K.sum_cup_mul_star_cup_snake hP p p
      rw [if_pos rfl] at k
      rw [← k]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have h2 : Bᴴ * B' = (Fintype.card K.H : ℂ) • 1 := by
    have e := congrArg Matrix.conjTranspose h1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, star_natCast] at e
    exact e
  have h3 : B'ᴴ * B' = Bᴴ * B := by
    ext u u'
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact Fintype.sum_equiv (Equiv.prodComm K.H K.H) _ _ fun p => rfl
  have hWA : Aᴴ * W = Bᴴ := by
    have e := congrArg Matrix.conjTranspose hB
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at e
  have e0 : (A - W * B)ᴴ * (A - W * B) = Aᴴ * A - Bᴴ * B := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      ← Matrix.mul_assoc Aᴴ W B, hWA, Matrix.mul_assoc Bᴴ Wᴴ A, hB, Matrix.mul_assoc Bᴴ Wᴴ,
      ← Matrix.mul_assoc Wᴴ W B, hW, Matrix.one_mul]
    abel
  have e1 : (A - W * B')ᴴ * (A - W * B') = Aᴴ * A - Bᴴ * B' - B'ᴴ * B + Bᴴ * B := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      ← Matrix.mul_assoc Aᴴ W B', hWA, Matrix.mul_assoc B'ᴴ Wᴴ A, hB, Matrix.mul_assoc B'ᴴ Wᴴ,
      ← Matrix.mul_assoc Wᴴ W B', hW, Matrix.one_mul, h3]
    abel
  have hsum : (A - W * B)ᴴ * (A - W * B) + (A - W * B')ᴴ * (A - W * B') = 0 := by
    rw [e0, e1, h1, h2, hA]
    abel
  exact sub_eq_zero.mp (eq_zero_of_add_gram_eq_zero _ _ hsum)

end FrobCode

section Hat

variable {Cw : Type} [Fintype Cw] [DecidableEq Cw] {n : Type} [Fintype n] [DecidableEq n]

/-- **The cup carries a matrix of a multiplicative orthogonal family to its adjoint**: for `ŵ_a ŵ_b = Σ_z m(z; a, b) ŵ_z`,
`Σ_z ŵ_z = 1`, `tr (ŵ_x^* ŵ_y) = [x = y] κ`, and `V = Σ_z conj m(z; ·, ·)` unitary and symmetric,
`Σ_x V(x, a) ŵ_x = ŵ_a^*`. -/
theorem hat_adjoint_eq_sum_cup (m : Matrix Cw (Cw × Cw) ℂ) (V : Matrix Cw Cw ℂ)
    (hV : ∀ y₁ y₂, ∑ z, star (m z (y₁, y₂)) = V y₁ y₂) (hVu : V * Vᴴ = 1) (hVs : Vᵀ = V)
    (hat : Cw → Matrix n n ℂ) (κ : ℝ) (hM : ∀ a b, hat a * hat b = ∑ z, m z (a, b) • hat z)
    (hU : ∑ z, hat z = 1) (hO : ∀ x y, ((hat x)ᴴ * hat y).trace = if x = y then (κ : ℂ) else 0) (a : Cw) :
    ∑ x, V x a • hat x = (hat a)ᴴ := by
  have hVu' : Vᴴ * V = 1 := mul_eq_one_comm.mp hVu
  have hsym : ∀ x y, V x y = V y x := fun x y => by
    have := congrFun (congrFun hVs y) x
    rwa [Matrix.transpose_apply] at this
  have hcol : ∑ x, star (V x a) * V x a = 1 := by
    have := congrFun (congrFun hVu' a) a
    rwa [Matrix.mul_apply, Matrix.one_apply_eq] at this
  have htr : ∀ z, (hat z).trace = κ := fun z => by
    have e : (hat z).trace = ((∑ u, hat u)ᴴ * hat z).trace := by
      rw [hU, Matrix.conjTranspose_one, Matrix.one_mul]
    rw [e, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum]
    simp only [hO, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  set Y := ∑ x, V x a • hat x with hY
  have hk : star (κ : ℂ) = κ := Complex.conj_ofReal κ
  have hYY : (Yᴴ * Y).trace = κ := by
    simp only [hY, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, hO, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [show ∑ x, V x a * (star (V x a) * (κ : ℂ)) = (∑ x, star (V x a) * V x a) * κ from by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by ring, hcol, one_mul]
  have e : ∀ x, ((hat x)ᴴ * (hat a)ᴴ).trace = (κ : ℂ) * V a x := fun x => by
    rw [← Matrix.conjTranspose_mul, Matrix.trace_conjTranspose, hM, Matrix.trace_sum]
    simp only [Matrix.trace_smul, htr, smul_eq_mul, star_sum, star_mul', hk]
    rw [← hV a x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => mul_comm _ _
  have hYa : (Yᴴ * (hat a)ᴴ).trace = κ := by
    have h1 : Yᴴ * (hat a)ᴴ = ∑ x, star (V x a) • ((hat x)ᴴ * (hat a)ᴴ) := by
      simp only [hY, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul, Matrix.smul_mul]
    rw [h1, Matrix.trace_sum]
    simp only [Matrix.trace_smul, e, smul_eq_mul]
    rw [show ∑ x, star (V x a) * ((κ : ℂ) * V a x) = (κ : ℂ) * ∑ x, star (V x a) * V x a from by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [hsym a x]; ring, hcol, mul_one]
  have haY : (((hat a)ᴴ)ᴴ * Y).trace = κ := by
    rw [Matrix.conjTranspose_conjTranspose]
    have e2 := congrArg star hYa
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose, hk] at e2
    exact e2
  have haa : (((hat a)ᴴ)ᴴ * (hat a)ᴴ).trace = κ := by
    rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm, hO, if_pos rfl]
  have h0 : ((Y - (hat a)ᴴ)ᴴ * (Y - (hat a)ᴴ)).trace = 0 := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub,
      Matrix.trace_sub, Matrix.trace_sub, hYY, hYa, haY, haa]
    ring
  exact sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h0)

end Hat

end SymPlGH.Evaluation.Odd.Codes
