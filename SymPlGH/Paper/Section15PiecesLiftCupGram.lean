module

public import SymPlGH.Paper.Section15StepsLiftsOfMaps

/-!
# The Gram of a vector read through two paddings

A vector `c` of `A ⊗ B` whose image under `1 ⊗ ψ_B` is `ψ_A^*` applied to `Q ⊗ w`, for two paddings `ψ_A`, `ψ_B` with
the partial traces `ptr_H (ψ^* ψ) = m`, `ψ_A ψ_A^* = Q ⊗ 1` and a vector `w` of `X_A ⊗ X_B` with the Gram `1` on
`X_A`, has the Gram `1` on `A`: `∑_y c(x, y) c̄(x', y) = δ_{x x'}`. Both sides of `∑ |(1 ⊗ ψ_B)(c ⊗ 1)|²` are computed,
once through `ψ_B` (giving `m` times the Gram of `c`) and once through `ψ_A` (giving `m`).

* `gram_eq_one_of_padding`: **the Gram of `c` is the identity**.

Paper: Lemma 15.43 (8b), rule (L2); the proof of Lemma 15.72 (*the calculus of the lifts*).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section PaddingGram

variable {A B H Xa Xb : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype H] [DecidableEq H]
  [Fintype Xa] [DecidableEq Xa] [Fintype Xb] [DecidableEq Xb]

/-- **The Gram of a vector read through two paddings is the identity**: if `(1 ⊗ ψ_B)(c ⊗ 1) = ψ_A^* (Q ⊗ w)`,
entrywise `∑_y ψ_B((h, x̄), (y, h₀)) c(x, y) = ∑_{h₁, x₁} ψ̄_A((h₁, x₁), (x, h)) Q(h₁, h₀) w(x₁, x̄)`, with
`ptr_H (ψ_A^* ψ_A) = ptr_H (ψ_B^* ψ_B) = m ≠ 0`, `ψ_A ψ_A^* ψ_A = ψ_A`, `ψ_A ψ_A^* = Q ⊗ 1`, `Q Q^* = Q` and
`∑_{x̄} w(x₁, x̄) w̄(x₂, x̄) = δ_{x₁ x₂}`, then `∑_y c(x, y) c̄(x', y) = δ_{x x'}`. -/
theorem gram_eq_one_of_padding (ψa : Matrix (H × Xa) (A × H) ℂ) (ψb : Matrix (H × Xb) (B × H) ℂ)
    (Q : Matrix H H ℂ) (c : A → B → ℂ) (w : Xa → Xb → ℂ) {m : ℂ} (hm : m ≠ 0)
    (ha : ptrR (ψaᴴ * ψa) = m • (1 : Matrix A A ℂ)) (hb : ptrR (ψbᴴ * ψb) = m • (1 : Matrix B B ℂ))
    (hpa : ψa * ψaᴴ * ψa = ψa) (hra : ψa * ψaᴴ = Q ⊗ₖ (1 : Matrix Xa Xa ℂ)) (hQ : Q * Qᴴ = Q)
    (hw : ∀ x₁ x₂, ∑ xb, w x₁ xb * star (w x₂ xb) = if x₁ = x₂ then 1 else 0)
    (hY : ∀ h₀ x h xb, ∑ y, ψb (h, xb) (y, h₀) * c x y =
      ∑ h₁, ∑ x₁, star (ψa (h₁, x₁) (x, h)) * (Q h₁ h₀ * w x₁ xb))
    (x x' : A) : ∑ y, c x y * star (c x' y) = if x = x' then 1 else 0 := by
  set Cm : Matrix A B ℂ := Matrix.of c with hCm
  set K : Matrix (B × H) (A × H) ℂ := Cmᵀ ⊗ₖ (1 : Matrix H H ℂ) with hK
  set Ym : Matrix (H × Xb) (A × H) ℂ := ψb * K with hYm
  set Wm : Matrix ((H × Xa) × Xb) H ℂ := Matrix.of fun r h₀ => Q r.1.1 h₀ * w r.1.2 r.2 with hWm
  set Zm : Matrix ((A × H) × Xb) H ℂ := Matrix.of fun r h₀ => Ym (r.1.2, r.2) (r.1.1, h₀) with hZm
  have hYe : ∀ h xb x h₀, Ym (h, xb) (x, h₀) = ∑ y, ψb (h, xb) (y, h₀) * c x y := by
    intro h xb x h₀
    simp only [hYm, hK, hCm, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hZ : Zm = (ψaᴴ ⊗ₖ (1 : Matrix Xb Xb ℂ)) * Wm := by
    ext ⟨⟨x, h⟩, xb⟩ h₀
    simp only [hZm, Matrix.of_apply, hYe, hY, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply, hWm, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  -- through `ψ_A`
  have hWW : ptrR (Wm * Wmᴴ) = Q ⊗ₖ (1 : Matrix Xa Xa ℂ) := by
    ext ⟨h₁, x₁⟩ ⟨h₂, x₂⟩
    have e := congrFun (congrFun hQ h₁) h₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at e
    simp only [ptrR, hWm, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_mul',
      Matrix.kroneckerMap_apply, Matrix.one_apply]
    have : ∀ xb, ∑ h₀, Q h₁ h₀ * w x₁ xb * (star (Q h₂ h₀) * star (w x₂ xb)) =
        (∑ h₀, Q h₁ h₀ * star (Q h₂ h₀)) * (w x₁ xb * star (w x₂ xb)) := by
      intro xb
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [this, e, ← Finset.mul_sum, hw, mul_ite, mul_one, mul_zero]
  have e1 : ptrR (ptrR (Zm * Zmᴴ)) = m • (1 : Matrix A A ℂ) := by
    have e : Zm * Zmᴴ = (ψaᴴ ⊗ₖ (1 : Matrix Xb Xb ℂ)) * (Wm * Wmᴴ) * (ψa ⊗ₖ (1 : Matrix Xb Xb ℂ)) := by
      rw [hZ, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_one]
      simp only [Matrix.mul_assoc]
    rw [e, ptrR_mul_kron_one, ptrR_kron_one_mul, hWW, ← hra]
    have : ψaᴴ * (ψa * ψaᴴ) * ψa = ψaᴴ * ψa := by
      rw [show ψaᴴ * (ψa * ψaᴴ) * ψa = ψaᴴ * (ψa * ψaᴴ * ψa) by simp only [Matrix.mul_assoc], hpa]
    rw [this, ha]
  -- through `ψ_B`
  have e2 : ptrR (Ymᴴ * Ym) = m • (Cmᵀᴴ * Cmᵀ) := by
    have e : Ymᴴ * Ym = (Cmᵀᴴ ⊗ₖ (1 : Matrix H H ℂ)) * (ψbᴴ * ψb) * (Cmᵀ ⊗ₖ (1 : Matrix H H ℂ)) := by
      rw [hYm, hK, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      simp only [Matrix.mul_assoc]
    rw [e, ptrR_mul_kron_one, ptrR_kron_one_mul, hb, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have k1 := congrFun (congrFun e1 x) x'
  have k2 := congrFun (congrFun e2 x') x
  have hS : ptrR (ptrR (Zm * Zmᴴ)) x x' = ptrR (Ymᴴ * Ym) x' x := by
    simp only [ptrR, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hZm, Fintype.sum_prod_type]
    conv_lhs => arg 2; ext h; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₀ _ => Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun xb _ => ?_
    ring
  rw [hS, k2] at k1
  simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.transpose_apply, hCm, Matrix.of_apply, smul_eq_mul] at k1
  have k3 : ∑ y, star (c x' y) * c x y = if x = x' then 1 else 0 := by
    exact mul_left_cancel₀ hm k1
  rw [← k3]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end PaddingGram

section LeftClosure

variable {K Yb Xa Wt : Type} [Fintype K] [DecidableEq K] [Fintype Yb] [DecidableEq Yb] [Fintype Xa]
  [DecidableEq Xa] [Fintype Wt] [DecidableEq Wt]

/-- A cup passed by the frame, read on the first passage: if `(1 ⊗ P_X)(P_Y ⊗ 1)(1 ⊗ c) = c ⊗ 1`, then
`P_Y (1 ⊗ c) = (1 ⊗ P_X^*)(c ⊗ 1)`, entrywise. -/
theorem passed_cup_first (Pb : Matrix (Yb × K) (K × Yb) ℂ) (Pa : Matrix (Xa × K) (K × Xa) ℂ) (c : Yb → Xa → ℂ)
    (hPa : Paᴴ * Pa = 1)
    (hH : ∀ y₁ x₁ κ₂ κ₀, ∑ β, ∑ x', Pa (x₁, κ₂) (β, x') * ∑ y', Pb (y₁, β) (κ₀, y') * c y' x' =
      if κ₂ = κ₀ then c y₁ x₁ else 0) (y₁ : Yb) (β : K) (κ : K) (x : Xa) :
    ∑ y', Pb (y₁, β) (κ, y') * c y' x = ∑ x₁, star (Pa (x₁, κ) (β, x)) * c y₁ x₁ := by
  set V : Matrix (K × Xa) Unit ℂ := Matrix.of fun p _ => ∑ y', Pb (y₁, p.1) (κ, y') * c y' p.2 with hV
  set Wv : Matrix (Xa × K) Unit ℂ := Matrix.of fun p _ => if p.2 = κ then c y₁ p.1 else 0 with hWv
  have h1 : Pa * V = Wv := by
    ext ⟨x₁, κ₂⟩ ⟨⟩
    simp only [hV, hWv, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply]
    exact hH y₁ x₁ κ₂ κ
  have h2 : V = Paᴴ * Wv := by rw [← h1, ← Matrix.mul_assoc, hPa, Matrix.one_mul]
  have e := congrFun (congrFun h2 (β, x)) ()
  simp only [hV, hWv, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, Matrix.conjTranspose_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  exact e

/-- **The closure from the left by a passed cup with the Gram `1` is the trace**, entrywise: for a cup `c` of
`Y ⊗ X` passed by the frame (`passed_cup_first`), with `∑_y c(y, x) c̄(y, x') = δ_{x x'}`, the closure
`(c^* ⊗ 1)(1_Y ⊗_𝒩 f)(c ⊗ 1)` of a map `f` of `𝒩 ⊗ X ⊗ W`, `1_Y ⊗_𝒩 f` carried past `Y` by `P_Y`, has the trace of
`f`. -/
theorem left_closure_trace {Un : Type} [Fintype Un] [Unique Un] (Pb : Matrix (Yb × K) (K × Yb) ℂ)
    (Pa : Matrix (Xa × K) (K × Xa) ℂ) (c : Matrix (Yb × Xa) Unit ℂ) (f : Matrix (K × (Xa × Wt)) (K × (Xa × Wt)) ℂ)
    (hPa : Paᴴ * Pa = 1)
    (hH : ∀ y₁ x₁ κ₂ κ₀, ∑ β, ∑ x', Pa (x₁, κ₂) (β, x') * ∑ y', Pb (y₁, β) (κ₀, y') * c (y', x') () =
      if κ₂ = κ₀ then c (y₁, x₁) () else 0)
    (hG : ∀ x x', ∑ y, c (y, x) () * star (c (y, x') ()) = if x = x' then 1 else 0) :
    (∑ κ : K, ∑ Y : Yb × Un, ∑ t : Xa × Wt, ∑ κ' : K, ∑ Y' : Yb × Un, ∑ t' : Xa × Wt,
      if t'.2 = t.2 then
        (∑ Y₁ : Yb × Un, ∑ β, ∑ β', star (Pb (Y₁.1, β) (κ, Y.1)) * f (β, t) (β', t') * Pb (Y₁.1, β') (κ', Y'.1)) *
          ((if κ' = κ then 1 else 0) * (c (Y'.1, t'.1) () * star (c (Y.1, t.1) ())))
      else 0) = ∑ κ, ∑ t, f (κ, t) (κ, t) := by
  set V : K → Yb → K → Xa → ℂ := fun κ y₁ β x => ∑ y, Pb (y₁, β) (κ, y) * c (y, x) () with hV
  have hVP : ∀ κ y₁ β x, V κ y₁ β x = ∑ x₁, star (Pa (x₁, κ) (β, x)) * c (y₁, x₁) () := fun κ y₁ β x =>
    passed_cup_first Pb Pa (fun y x => c (y, x) ()) hPa hH y₁ β κ x
  -- `∑_κ ∑_{y₁} V̄ V = 1`
  have hVV : ∀ β x β' x', ∑ κ, ∑ y₁, star (V κ y₁ β x) * V κ y₁ β' x' = if (β, x) = (β', x') then 1 else 0 := by
    intro β x β' x'
    have e := congrFun (congrFun hPa (β', x')) (β, x)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply] at e
    have hC : ∀ x₁ x₂, ∑ y, star (c (y, x₁) ()) * c (y, x₂) () = if x₁ = x₂ then 1 else 0 := by
      intro x₁ x₂
      rw [show ∑ y, star (c (y, x₁) ()) * c (y, x₂) () = star (∑ y, c (y, x₁) () * star (c (y, x₂) ())) by
        rw [star_sum]; exact Finset.sum_congr rfl fun y _ => by rw [star_mul', star_star, mul_comm], hG]
      split_ifs <;> simp
    simp only [hVP]
    calc ∑ κ, ∑ y₁, star (∑ x₁, star (Pa (x₁, κ) (β, x)) * c (y₁, x₁) ()) *
          ∑ x₁, star (Pa (x₁, κ) (β', x')) * c (y₁, x₁) ()
        = ∑ κ, ∑ x₁, ∑ x₂, Pa (x₂, κ) (β, x) * star (Pa (x₁, κ) (β', x')) *
            ∑ y₁, star (c (y₁, x₂) ()) * c (y₁, x₁) () := by
          refine Finset.sum_congr rfl fun κ _ => ?_
          simp only [star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun y₁ _ => by ring
      _ = ∑ κ, ∑ x₁, Pa (x₁, κ) (β, x) * star (Pa (x₁, κ) (β', x')) := by
          simp only [hC, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      _ = ∑ x₁, ∑ κ, star (Pa (x₁, κ) (β', x')) * Pa (x₁, κ) (β, x) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = _ := by rw [e]; simp only [eq_comm]
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  have hT : (∑ β : K, ∑ x : Xa, ∑ w : Wt, ∑ β' : K, ∑ x' : Xa, f (β, x, w) (β', x', w) *
      ∑ κ, ∑ y₁, star (V κ y₁ β x) * V κ y₁ β' x') = ∑ β : K, ∑ x : Xa, ∑ w : Wt, f (β, x, w) (β, x, w) := by
    simp only [hVV, Prod.mk.injEq, mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  refine Eq.trans ?_ hT
  let e : (K × Yb × Xa × Wt × Yb × Xa × Yb × K × K) ≃ (K × Xa × Wt × K × Xa × K × Yb × Yb × Yb) :=
    { toFun := fun p => (p.2.2.2.2.2.2.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.2.2.2.2, p.2.2.2.2.2.1, p.1,
        p.2.2.2.2.2.2.1, p.2.2.2.2.1, p.2.1)
      invFun := fun q => (q.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2, q.2.1, q.2.2.1, q.2.2.2.2.2.2.2.1, q.2.2.2.2.1,
        q.2.2.2.2.2.2.1, q.1, q.2.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine Eq.trans (b := ∑ p : K × Yb × Xa × Wt × Yb × Xa × Yb × K × K,
    star (Pb (p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.1) (p.1, p.2.1)) *
      f (p.2.2.2.2.2.2.2.1, p.2.2.1, p.2.2.2.1) (p.2.2.2.2.2.2.2.2, p.2.2.2.2.2.1, p.2.2.2.1) *
      Pb (p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2) (p.1, p.2.2.2.2.1) *
      (c (p.2.2.2.2.1, p.2.2.2.2.2.1) () * star (c (p.2.1, p.2.2.1) ()))) ?_
    (Eq.trans (Fintype.sum_equiv e _ (fun q : K × Xa × Wt × K × Xa × K × Yb × Yb × Yb =>
      f (q.1, q.2.1, q.2.2.1) (q.2.2.2.1, q.2.2.2.2.1, q.2.2.1) *
        (star (Pb (q.2.2.2.2.2.2.1, q.1) (q.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2)) *
          star (c (q.2.2.2.2.2.2.2.2, q.2.1) ()) *
          (Pb (q.2.2.2.2.2.2.1, q.2.2.2.1) (q.2.2.2.2.2.1, q.2.2.2.2.2.2.2.1) *
            c (q.2.2.2.2.2.2.2.1, q.2.2.2.2.1) ()))) (fun p => ?_)) ?_)
  · simp only [Fintype.sum_prod_type, Finset.sum_mul]
  · simp only [e, Equiv.coe_fn_mk]
    ring
  · simp only [Fintype.sum_prod_type, hV, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]

end LeftClosure

/-- **A square matrix with the Gram `1` on its rows has the Gram `1` on its columns**: from
`∑_y c(x, y) c̄(x', y) = δ_{x x'}` follows `∑_y c(y, x) c̄(y, x') = δ_{x x'}`. -/
theorem gram_second_of_gram {L : Type} [Fintype L] [DecidableEq L] (c : L → L → ℂ)
    (h : ∀ x x', ∑ y, c x y * star (c x' y) = if x = x' then 1 else 0) (x x' : L) :
    ∑ y, c y x * star (c y x') = if x = x' then 1 else 0 := by
  have h1 : Matrix.of c * (Matrix.of c)ᴴ = 1 := by
    ext x x'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    exact h x x'
  have h2 : (Matrix.of c)ᴴ * Matrix.of c = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl L)).mp h1
  have e := congrFun (congrFun h2 x') x
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply] at e
  rw [show ∑ y, c y x * star (c y x') = ∑ y, star (c y x') * c y x from
    Finset.sum_congr rfl fun _ _ => mul_comm _ _, e]
  simp only [eq_comm]

end SymPlGH.Paper.Section15Steps
