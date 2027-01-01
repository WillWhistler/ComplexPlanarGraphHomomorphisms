module

public import SymPlGH.Hardness.Ordinary.Chart.HammingIso
public import SymPlGH.Hardness.Ordinary.Chart.Endpoint

/-!
# The coherent cube metric from the Kronecker form

See Lemma 35.4, after the Kronecker form: the row sums give
`((1 + z)/2)^e ∏_c (1 + t_c(z)) = 1`. So the polynomials
`g_c(z) := (1 + z)^e + 2^e Q_i(z)(x₀, x_c) = (1 + z)^e (1 + t_c(z))` have the product
`2^e (1 + z)^{e² − e}`, and by unique factorisation `g_c = γ_c (1 + z)^{k_c}`. `Q_i(0) = m⁻¹ J`
gives `t_c(0) = 1`, so `γ_c = 2`; `Q_i(1) = I` gives `t_c(1) = 0`, so `k_c = e − 1`. Hence
`t_c(z) = (1 − z)/(1 + z)` and `Q_i(z)(x, x') = 2^{−e} λ_{d(x, x')}(z)`. For fixed `z` in `(0, 1)`
the values `λ_r(z)`, `0 ≤ r ≤ e`, are distinct; so `d_{(i,p)} = d_{(i,1)}`.

`isotropic_of_kronecker`: a polynomial family `Q(z)` of matrices on the cube
labels with diagonal `((1 + z)/2)^e`, unit row sums, `Q(0) = 2^{−e} J`,
`Q(1) = I`, and, at infinitely many `z ∈ (0, 1)`, a product form
`c ∏_l (1 or t_l)` in the chart `ψ`, is
`Q(z)(x, y) = 2^{−e} (1 + z)^{e − d} (1 − z)^d`, `d = |ψ x + ψ y|`.
`hamming_eq_of_kronecker`: two charts with this property induce one metric.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Hardness.Ordinary Polynomial
open scoped BigOperators
open Classical

variable {e : ℕ}

/-- The Ising entry between `0` and `e_c` is `t_c`. -/
theorem isingEntry_zero_unit (t : Fin e → ℝ) (c : Fin e) : isingEntry t 0 (unitVec c) = t c := by
  unfold isingEntry unitVec
  rw [Finset.prod_eq_single c]
  · simp
  · intro d _ hd; simp [hd]
  · simp

/-- A row sum of the Ising matrix with parameters `t` is `∏ (1 + t_l)`. -/
theorem sum_isingEntry (t : Fin e → ℝ) (x : Cube e) :
    ∑ y, isingEntry t x y = ∏ l, (1 + t l) := by
  unfold isingEntry
  rw [← Fintype.prod_sum (fun l (b : ZMod 2) => if x l = b then (1 : ℝ) else t l)]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [show ∀ f : ZMod 2 → ℝ, ∑ b, f b = f 0 + f 1 from fun f => Fin.sum_univ_two f]
  rcases zmod2_cases (x l) with h | h <;> rw [h] <;> simp (config := {decide := true}) [add_comm]

/-- The number of coordinates where two cube labels differ is the weight of
their sum. -/
theorem card_ne_eq_hamming (x y : Cube e) :
    (Finset.univ.filter fun l => ¬ x l = y l).card = hamming (x + y) := by
  unfold hamming
  congr 1
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply]
  rcases zmod2_cases (x l) with h | h <;> rcases zmod2_cases (y l) with h' | h' <;>
    rw [h, h'] <;> decide

/-- The Hamming weight of a point of the cube is at most the dimension. -/
theorem hamming_le (x : Cube e) : hamming x ≤ e := by
  unfold hamming
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- A product of two-valued factors. -/
theorem prod_two_values (x y : Cube e) (a b : ℝ) :
    ∏ l, (if x l = y l then a else b) = a ^ (e - hamming (x + y)) * b ^ hamming (x + y) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, card_ne_eq_hamming]
  congr 2
  have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun l => x l = y l)
  rw [card_ne_eq_hamming, Finset.card_univ, Fintype.card_fin] at h1
  omega

/-- **(Lemma 35.4) after the Kronecker form.** -/
theorem isotropic_of_kronecker (he : 1 ≤ e) (Q : ℝ → Matrix (Cube e) (Cube e) ℝ)
    (ψ : Cube e ≃ Cube e) (S : Set ℝ) (hS : S.Infinite) (hS1 : ∀ z ∈ S, 0 < z ∧ z < 1)
    (poly : ∀ x y, ∃ q : ℝ[X], ∀ z, Q z x y = q.eval z)
    (diag : ∀ z x, Q z x x = ((1 + z) / 2) ^ e)
    (rows : ∀ z ∈ S, ∀ x, ∑ y, Q z x y = 1)
    (Q0 : ∀ x y, Q 0 x y = ((2 : ℝ) ^ e)⁻¹)
    (Q1 : ∀ x y, Q 1 x y = if x = y then 1 else 0)
    (kron : ∀ z ∈ S, ∃ (c : ℝ) (t : Fin e → ℝ), ∀ x y, Q z x y = c * isingEntry t (ψ x) (ψ y)) :
    ∀ z x y, Q z x y = ((2 : ℝ) ^ e)⁻¹ * (1 + z) ^ (e - hamming (ψ x + ψ y)) *
      (1 - z) ^ hamming (ψ x + ψ y) := by
  choose q hq using poly
  let x₀ := ψ.symm 0
  let xc : Fin e → Cube e := fun c => ψ.symm (unitVec c)
  -- the product form at a point of `S`, normalized
  have form : ∀ z ∈ S, ∀ x y, Q z x y = ((1 + z) / 2) ^ e *
      isingEntry (fun c => (2 : ℝ) ^ e * ((1 + z) ^ e)⁻¹ * Q z x₀ (xc c)) (ψ x) (ψ y) := by
    intro z hz x y
    obtain ⟨c, t, ht⟩ := kron z hz
    have hc : c = ((1 + z) / 2) ^ e := by
      have := ht x₀ x₀
      rw [diag, isingEntry] at this
      simp only [↓reduceIte, Finset.prod_const_one, mul_one] at this
      exact this.symm
    have htc : ∀ l, t l = (2 : ℝ) ^ e * ((1 + z) ^ e)⁻¹ * Q z x₀ (xc l) := by
      intro l
      rw [ht x₀ (xc l)]
      simp only [x₀, xc, Equiv.apply_symm_apply, isingEntry_zero_unit, hc]
      have : (1 + z) ≠ 0 := by have := hS1 z hz; linarith
      rw [div_pow]
      field_simp
    rw [ht, hc]
    congr 1
    unfold isingEntry
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [htc]
  -- the polynomials `g_c`
  let g : Fin e → ℝ[X] := fun c => (1 + X) ^ e + C ((2 : ℝ) ^ e) * q x₀ (xc c)
  have g_eval : ∀ z ∈ S, ∀ c, (g c).eval z =
      (1 + z) ^ e * (1 + (2 : ℝ) ^ e * ((1 + z) ^ e)⁻¹ * Q z x₀ (xc c)) := by
    intro z hz c
    have : (1 + z) ^ e ≠ 0 := pow_ne_zero _ (by have := hS1 z hz; linarith)
    simp only [g, eval_add, eval_pow, eval_one, eval_X, eval_mul, eval_C, ← hq]
    field_simp
  have prod_eval : ∀ z ∈ S, (∏ c, g c).eval z = (C ((2 : ℝ) ^ e) * (1 + X) ^ (e * e - e)).eval z := by
    intro z hz
    have h1 : (1 + z) ≠ 0 := by have := hS1 z hz; linarith
    have hrow := rows z hz x₀
    rw [Finset.sum_congr rfl (fun y _ => form z hz x₀ y), ← Finset.mul_sum] at hrow
    have hsum : ∑ y, isingEntry (fun c => (2 : ℝ) ^ e * ((1 + z) ^ e)⁻¹ * Q z x₀ (xc c)) (ψ x₀) (ψ y) =
        ∏ l, (1 + (2 : ℝ) ^ e * ((1 + z) ^ e)⁻¹ * Q z x₀ (xc l)) := by
      rw [← sum_isingEntry _ (ψ x₀)]
      exact Equiv.sum_comp ψ (fun w => isingEntry _ (ψ x₀) w)
    rw [hsum] at hrow
    rw [eval_prod, Finset.prod_congr rfl fun c _ => g_eval z hz c, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp only [eval_mul, eval_C, eval_pow, eval_add, eval_one, eval_X]
    have hP : ∏ l, (1 + (2 : ℝ) ^ e * ((1 + z) ^ e)⁻¹ * Q z x₀ (xc l)) = (2 / (1 + z)) ^ e := by
      rw [eq_inv_of_mul_eq_one_right hrow, ← inv_pow, inv_div]
    rw [hP, div_pow, ← pow_mul]
    have hee : (1 + z) ^ (e * e) = (1 + z) ^ (e * e - e) * (1 + z) ^ e := by
      rw [← pow_add]
      congr 1
      have : e ≤ e * e := Nat.le_mul_self e
      omega
    rw [hee]
    field_simp
  have prod_eq : ∏ c, g c = C ((2 : ℝ) ^ e) * (1 + X) ^ (e * e - e) := by
    apply Polynomial.eq_of_infinite_eval_eq
    exact hS.mono fun z hz => prod_eval z hz
  -- unique factorization
  have hprime : Prime ((1 : ℝ[X]) + X) := by
    have := Polynomial.prime_X_sub_C (-1 : ℝ)
    rwa [map_neg, map_one, sub_neg_eq_add, add_comm] at this
  have g_form : ∀ c, ∃ (γ : ℝ) (k : ℕ), γ ≠ 0 ∧ g c = C γ * (1 + X) ^ k := by
    intro c
    have hdvd : g c ∣ (1 + X) ^ (e * e - e) := by
      have h1 : g c ∣ ∏ c, g c := Finset.dvd_prod_of_mem g (Finset.mem_univ c)
      rw [prod_eq] at h1
      have hu : IsUnit (C ((2 : ℝ) ^ e)) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by positivity))
      exact (hu.dvd_mul_left).mp h1
    obtain ⟨k, -, hk⟩ := (dvd_prime_pow hprime _).mp hdvd
    obtain ⟨u, hu⟩ := hk.symm
    obtain ⟨γ, hγ, hu'⟩ := Polynomial.isUnit_iff.mp u.isUnit
    refine ⟨γ, k, hγ.ne_zero, ?_⟩
    rw [← hu, ← hu', mul_comm]
  -- the values at `0` and `1`
  have t_val : ∀ c, ∀ z ∈ S, (2 : ℝ) ^ e * ((1 + z) ^ e)⁻¹ * Q z x₀ (xc c) = (1 - z) / (1 + z) := by
    intro c z hz
    obtain ⟨γ, k, hγ, hgk⟩ := g_form c
    have h0 : (g c).eval 0 = 2 := by
      simp only [g, eval_add, eval_pow, eval_one, eval_X, eval_mul, eval_C, ← hq, Q0]
      norm_num
    have hx : x₀ ≠ xc c := by
      intro h
      have := congrArg ψ h
      simp only [x₀, xc, Equiv.apply_symm_apply] at this
      have h2 := congrFun this c
      simp [unitVec] at h2
    have h1 : (g c).eval 1 = 2 ^ e := by
      simp only [g, eval_add, eval_pow, eval_one, eval_X, eval_mul, eval_C, ← hq, Q1, hx, ↓reduceIte]
      norm_num
    rw [hgk] at h0 h1
    simp only [eval_mul, eval_C, eval_pow, eval_add, eval_one, eval_X, add_zero, one_pow,
      mul_one] at h0 h1
    subst h0
    have hk : k = e - 1 := by
      have : (2 : ℝ) * 2 ^ k = 2 ^ e := by rw [← h1]; norm_num
      rw [← pow_succ'] at this
      have := Nat.pow_right_injective (le_refl 2) (by exact_mod_cast this : 2 ^ (k + 1) = 2 ^ e)
      omega
    have hg := g_eval z hz c
    set T := (2 : ℝ) ^ e * ((1 + z) ^ e)⁻¹ * Q z x₀ (xc c) with hT
    rw [hgk, hk] at hg
    simp only [eval_mul, eval_C, eval_pow, eval_add, eval_one, eval_X] at hg
    have h1z : (1 + z) ≠ 0 := by have := hS1 z hz; linarith
    have hpe : (1 + z) ^ e = (1 + z) ^ (e - 1) * (1 + z) := by
      rw [← pow_succ]; congr 1; omega
    rw [hpe] at hg
    have hpos : (1 + z) ^ (e - 1) ≠ 0 := pow_ne_zero _ h1z
    have key : 2 = (1 + z) * (1 + T) :=
      mul_left_cancel₀ hpos (by linear_combination hg)
    rw [eq_div_iff h1z]
    linear_combination (-1 : ℝ) * key
  have onS : ∀ z ∈ S, ∀ x y, Q z x y = ((2 : ℝ) ^ e)⁻¹ * (1 + z) ^ (e - hamming (ψ x + ψ y)) *
      (1 - z) ^ hamming (ψ x + ψ y) := by
    intro z hz x y
    have h1z : (1 + z) ≠ 0 := by have := hS1 z hz; linarith
    rw [form z hz x y]
    have ht : (fun c => (2 : ℝ) ^ e * ((1 + z) ^ e)⁻¹ * Q z x₀ (xc c)) = fun _ => (1 - z) / (1 + z) :=
      funext fun c => t_val c z hz
    rw [ht]
    unfold isingEntry
    rw [show ((1 + z) / 2) ^ e = ∏ _l : Fin e, (1 + z) / 2 by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin], ← Finset.prod_mul_distrib]
    rw [Finset.prod_congr rfl (fun l _ => show (1 + z) / 2 * (if ψ x l = ψ y l then 1 else (1 - z) / (1 + z)) =
        (if ψ x l = ψ y l then (1 + z) / 2 else (1 - z) / 2) by split_ifs <;> field_simp)]
    rw [prod_two_values, div_pow, div_pow]
    have hd := hamming_le (ψ x + ψ y)
    have h2 : (2 : ℝ) ^ e = 2 ^ (e - hamming (ψ x + ψ y)) * 2 ^ hamming (ψ x + ψ y) := by
      rw [← pow_add]; congr 1; omega
    rw [h2]
    field_simp
  intro z x y
  have hpoly : q x y = C ((2 : ℝ) ^ e)⁻¹ * (1 + X) ^ (e - hamming (ψ x + ψ y)) *
      (1 - X) ^ hamming (ψ x + ψ y) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine hS.mono fun w hw => ?_
    simp only [Set.mem_ofPred_eq, ← hq, onS w hw x y, eval_mul, eval_C, eval_pow, eval_add,
      eval_one, eval_X, eval_sub]
  rw [hq, hpoly]
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_one, eval_X, eval_sub]

/-- **The coherent metric** (Lemma 35.4): two charts in which the same family has
the product form induce the same Hamming metric. -/
theorem hamming_eq_of_isotropic (Q : ℝ → Matrix (Cube e) (Cube e) ℝ) (ψ ψ' : Cube e ≃ Cube e)
    (h : ∀ z x y, Q z x y = ((2 : ℝ) ^ e)⁻¹ * (1 + z) ^ (e - hamming (ψ x + ψ y)) *
      (1 - z) ^ hamming (ψ x + ψ y))
    (h' : ∀ z x y, Q z x y = ((2 : ℝ) ^ e)⁻¹ * (1 + z) ^ (e - hamming (ψ' x + ψ' y)) *
      (1 - z) ^ hamming (ψ' x + ψ' y)) (x y : Cube e) :
    hamming (ψ x + ψ y) = hamming (ψ' x + ψ' y) := by
  have e1 := (h (1 / 3) x y).symm.trans (h' (1 / 3) x y)
  set d := hamming (ψ x + ψ y)
  set d' := hamming (ψ' x + ψ' y)
  have hd := hamming_le (ψ x + ψ y)
  have hd' := hamming_le (ψ' x + ψ' y)
  -- `(4/3)^{e-d} (2/3)^d = (4/3)^e 2^{-d}`
  have key : ∀ k, k ≤ e → (1 + 1 / 3 : ℝ) ^ (e - k) * (1 - 1 / 3) ^ k = (4 / 3) ^ e * (2 ^ k)⁻¹ := by
    intro k hk
    have : (4 / 3 : ℝ) ^ e = (4 / 3) ^ (e - k) * (4 / 3) ^ k := by rw [← pow_add]; congr 1; omega
    rw [this]
    norm_num
    rw [div_pow, div_pow, div_pow]
    field_simp
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hinv : ((2 : ℝ) ^ e)⁻¹ ≠ 0 := by positivity
  rw [mul_assoc, mul_assoc] at e1
  have e2 := mul_left_cancel₀ hinv e1
  rw [key d hd, key d' hd'] at e2
  have e3 : ((2 : ℝ) ^ d)⁻¹ = (2 ^ d')⁻¹ := mul_left_cancel₀ (by positivity) e2
  have e4 : (2 : ℝ) ^ d = 2 ^ d' := inv_injective e3
  exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast e4)

end SymPlGH.Hardness.Ordinary.Chart
