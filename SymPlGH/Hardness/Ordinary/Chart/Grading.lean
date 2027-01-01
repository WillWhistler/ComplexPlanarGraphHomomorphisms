module

public import SymPlGH.Hardness.Ordinary.Chart.CubeMetric

@[expose] public section

attribute [local simp] Function.swap

/-!
# The grading from the isotropic diamond

Lemma 35.4: by the cube form of `R(z)`, `A_k(z) = I_s ⊗ W(z)^{⊗e}` with
`W(z)^{⊗e} = m⁻¹ Σ_v λ_{|v|}(z) χ_v χ_vᵀ`, so by the block formula of the diamond
`P_i(z)(j, j') = m (h n²)⁻¹ Σ_{k, p'', v} λ_{|v|}(z) |B_{(ik,p'',v)}(j, j')|²`; by the Hamming form of `P_i(z)`
and the linear independence of the `λ_r`, every `B_{(ik,p'',v)}(j, j')` with `|v| ≠ d_i(x, x')` vanishes.

* `kernel_walsh`: `z^{|y + y'|} = 2^{−e} Σ_v λ_{|v|}(z) χ_v(y) χ_v(y')`,
  `λ_r(z) = (1 + z)^{e − r} (1 − z)^r` (`lam`);
* `quad_walsh`: the quadratic form of `W(z)^{⊗e}` in the Walsh basis;
* `lam_independent`: the `λ_r`, `r ≤ e`, are linearly independent functions
  of real `z`;
* `wcoef_eq_zero_of_quadratic`: if `Σ_k ⟨w_k, W(z)^{⊗e} w_k⟩ = C λ_d(z)`
  for all real `z`, every Walsh coefficient of every `w_k` off the level
  `|v| = d` vanishes.
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Hardness.Ordinary Polynomial
open scoped BigOperators
open Classical

variable {e : ℕ}

/-- `λ_r(z) = (1 + z)^{e − r} (1 − z)^r`. -/
def lam (e r : ℕ) (z : ℂ) : ℂ := (1 + z) ^ (e - r) * (1 - z) ^ r

/-- The sign of a finite sum of bits is the product of the signs. -/
theorem bitSign_finsetSum (s : Finset (Fin e)) (f : Fin e → ZMod 2) :
    bitSign (∑ c ∈ s, f c) = ∏ c ∈ s, bitSign (f c) := by
  induction s using Finset.induction_on with
  | empty => simp [bitSign_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, bitSign_add, ih]

/-- A Walsh character is the product of the coordinate signs. -/
theorem walsh_eq_prod_coords (v u : Cube e) : walsh v u = ∏ c, bitSign (v c * u c) := by
  unfold walsh; exact bitSign_finsetSum _ _

/-- The eigenvalue `λ_{|v|}(z)` is the product of `1 + z` over the zero coordinates and `1 - z`
    over the others. -/
theorem lam_eq_prod (v : Cube e) (z : ℂ) :
    lam e (hamming v) z = ∏ c, (if v c = 0 then 1 + z else 1 - z) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun c => v c = 0)
  have h2 : (Finset.univ.filter fun c => ¬ v c = 0).card = hamming v := rfl
  rw [Finset.card_univ, Fintype.card_fin, h2] at h1
  unfold lam
  rw [h2]
  congr 2
  omega

/-- **The Walsh expansion of the isotropic kernel.** -/
theorem kernel_walsh (z : ℂ) (y y' : Cube e) :
    z ^ hamming (y + y') =
      ((2 : ℂ) ^ e)⁻¹ * ∑ v, lam e (hamming v) z * walsh v y * walsh v y' := by
  set u := y + y'
  have hterm : ∀ v, lam e (hamming v) z * walsh v y * walsh v y' =
      ∏ c, ((if v c = 0 then 1 + z else 1 - z) * bitSign (v c * u c)) := by
    intro v
    rw [mul_assoc, ← walsh_add_right, lam_eq_prod, walsh_eq_prod_coords, ← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl fun v _ => hterm v]
  rw [← Fintype.prod_sum (fun c (b : ZMod 2) =>
    (if b = 0 then 1 + z else 1 - z) * bitSign (b * u c))]
  have hc : ∀ c, ∑ b : ZMod 2, (if b = 0 then 1 + z else 1 - z) * bitSign (b * u c) =
      2 * (if u c = 0 then 1 else z) := by
    intro c
    rw [show ∀ f : ZMod 2 → ℂ, ∑ b, f b = f 0 + f 1 from fun f => Fin.sum_univ_two f]
    rcases zmod2_cases (u c) with h | h <;> rw [h] <;>
      simp (config := {decide := true}) [bitSign_zero, bitSign_one] <;> ring
  rw [Finset.prod_congr rfl fun c _ => hc c, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← mul_assoc, inv_mul_cancel₀ two_pow_ne_zero, one_mul]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  rfl

/-- **The quadratic form of the isotropic kernel in the Walsh basis.** -/
theorem quad_walsh (w : Cube e → ℂ) (z : ℂ) :
    ∑ y, ∑ y', z ^ hamming (y + y') * (w y * star (w y')) =
      ((2 : ℂ) ^ e)⁻¹ * ∑ v, lam e (hamming v) z * (wcoef w v * star (wcoef w v)) := by
  have hs : ∀ v, star (wcoef w v) = ∑ y', star (w y') * walsh v y' := by
    intro v
    unfold wcoef
    rw [star_sum]
    exact Finset.sum_congr rfl fun y' _ => by rw [star_mul, star_walsh, mul_comm]
  calc ∑ y, ∑ y', z ^ hamming (y + y') * (w y * star (w y'))
      = ∑ y, ∑ y', ∑ v, ((2 : ℂ) ^ e)⁻¹ *
          (lam e (hamming v) z * (w y * walsh v y * (star (w y') * walsh v y'))) := by
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
        rw [kernel_walsh, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ = ∑ v, ∑ y, ∑ y', ((2 : ℂ) ^ e)⁻¹ *
          (lam e (hamming v) z * (w y * walsh v y * (star (w y') * walsh v y'))) := by
        conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
        exact Finset.sum_comm
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [hs v]
        unfold wcoef
        rw [Finset.sum_mul_sum]
        simp only [Finset.mul_sum]

/-- **The `λ_r` are linearly independent** as functions of real `z`. -/
theorem lam_independent (c : ℕ → ℂ)
    (h : ∀ z : ℝ, ∑ r ∈ Finset.range (e + 1), c r * lam e r z = 0) : ∀ r ≤ e, c r = 0 := by
  let P : ℂ[X] := ∑ r ∈ Finset.range (e + 1), C (c r) * X ^ r
  let f : ℝ → ℂ := fun z => ((1 - z) / (1 + z) : ℂ)
  have root : ∀ z : ℝ, -1 < z → P.IsRoot (f z) := by
    intro z hz
    have h1 : (1 + (z : ℂ)) ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith
    have hz' := h z
    simp only [Polynomial.IsRoot, P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, f]
    have : ∑ r ∈ Finset.range (e + 1), c r * lam e r z =
        (1 + (z : ℂ)) ^ e * ∑ r ∈ Finset.range (e + 1), c r * ((1 - z) / (1 + z)) ^ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hre : r ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      unfold lam
      rw [div_pow]
      have : (1 + (z : ℂ)) ^ e = (1 + z) ^ (e - r) * (1 + z) ^ r := by
        rw [← pow_add]; congr 1; omega
      rw [this]
      field_simp
    rw [this] at hz'
    exact (mul_eq_zero.mp hz').resolve_left (pow_ne_zero _ h1)
  have inj : Set.InjOn f (Set.Ioi (-1)) := by
    intro z hz z' hz' hzz
    simp only [f] at hzz
    have h1 : (1 + (z : ℂ)) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith [Set.mem_Ioi.mp hz]
    have h2 : (1 + (z' : ℂ)) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith [Set.mem_Ioi.mp hz']
    rw [div_eq_div_iff h1 h2] at hzz
    have := congrArg Complex.re hzz
    simp at this
    linarith
  have hinf : (f '' Set.Ioi (-1)).Infinite := (Set.Ioi_infinite (-1)).image inj
  have hP : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P
    (hinf.mono (by rintro _ ⟨z, hz, rfl⟩; exact root z hz))
  intro r hr
  have := congrArg (fun Q : ℂ[X] => Q.coeff r) hP
  simp only [P, Polynomial.finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
  rw [Finset.sum_eq_single r] at this
  · simpa using this
  · intro b _ hb; simp [Ne.symm hb]
  · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) hn

/-- **The grading from the isotropic quadratic forms** (Lemma 35.4). -/
theorem wcoef_eq_zero_of_quadratic {κ : Type} [Fintype κ] (w : κ → Cube e → ℂ) (C0 : ℂ) (d : ℕ)
    (hd : d ≤ e)
    (h : ∀ z : ℝ, ∑ k, ∑ y, ∑ y', (z : ℂ) ^ hamming (y + y') * (w k y * star (w k y')) =
      C0 * lam e d z) :
    ∀ k v, hamming v ≠ d → wcoef (w k) v = 0 := by
  let S : Cube e → ℝ := fun v => ∑ k, Complex.normSq (wcoef (w k) v)
  have hS : ∀ v, ((S v : ℝ) : ℂ) = ∑ k, wcoef (w k) v * star (wcoef (w k) v) := by
    intro v
    simp only [S, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, Complex.mul_conj]
  let T : ℕ → ℝ := fun r => ∑ v ∈ Finset.univ.filter (fun v => hamming v = r), S v
  have hsum : ∀ z : ℝ, ∑ r ∈ Finset.range (e + 1),
      (((2 : ℂ) ^ e)⁻¹ * (T r : ℂ) - if r = d then C0 else 0) * lam e r z = 0 := by
    intro z
    have hz := h z
    simp only [quad_walsh] at hz
    rw [← Finset.mul_sum, Finset.sum_comm] at hz
    simp only [← Finset.mul_sum] at hz
    have hgroup : ∑ v, lam e (hamming v) z * ∑ k, wcoef (w k) v * star (wcoef (w k) v) =
        ∑ r ∈ Finset.range (e + 1), lam e r z * (T r : ℂ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := hamming) (t := Finset.range (e + 1))
        (fun v _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hamming_le v)))]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [T, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [(Finset.mem_filter.mp hv).2, hS, Finset.mul_sum]
    rw [hgroup] at hz
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_range, Nat.lt_succ_of_le hd, ↓reduceIte]
    rw [← hz, Finset.mul_sum]
    simp only [mul_assoc, mul_comm (lam e _ z)]
    ring_nf
  have hT : ∀ r, r ≤ e → r ≠ d → T r = 0 := by
    intro r hr hrd
    have := lam_independent _ hsum r hr
    simp only [hrd, ↓reduceIte, sub_zero, mul_eq_zero, inv_eq_zero, pow_eq_zero_iff',
      two_ne_zero, false_and, false_or] at this
    exact_mod_cast this
  intro k v hv
  have hTv := hT (hamming v) (hamming_le v) hv
  have hnn : ∀ v' ∈ Finset.univ.filter (fun v' => hamming v' = hamming v), 0 ≤ S v' :=
    fun v' _ => Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
  have hSv := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hTv v (by simp)
  have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg _)).mp hSv k
    (Finset.mem_univ k)
  exact Complex.normSq_eq_zero.mp hk

end SymPlGH.Hardness.Ordinary.Chart
