module

public import SymPlGH.Paper.LoopGenerators.PrintedCoefficients

/-!
# Small coefficients, the sharp bound (Lemma 44.6)

Let `J` integer vectors `v_i` with `K` entries be given, the absolute values of the entries of each
having a sum at most `s ≥ 1`, and let `u` be an integer combination of them. Then
`u = ∑ x_i v_i` with integers `x_i` of absolute value at most `s^K (1 + ‖u‖ + J s^(K+1))`, where
`‖u‖` is the sum of the absolute values of the entries of `u`. The rows of a basis with a nonzero
maximal minor are distinct, so each coefficient receives one Cramer coefficient at most.

* `exists_small_coeffs_sharp`: the bound for integer rows and an integer `s`.
* `small_coefficients_sharp`: Lemma 44.6 for integer `s`; `small_coefficients_sharp_real`: for a
  real `s ≥ 1`.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops

open Matrix

/-- **Small integer coefficients, sharp form**: an integer combination of rows of absolute sum at
most `ℓ ≥ 1` is also a combination with coefficients of absolute value at most
`ℓ^E (1 + ‖v‖₁ + m ℓ^(E+1))`. -/
theorem exists_small_coeffs_sharp {m E : ℕ} (R : Fin m → Fin E → ℤ) {ℓ : ℤ} (hℓ : 1 ≤ ℓ)
    (hR : ∀ i, ∑ j, |R i j| ≤ ℓ) (y : Fin m → ℤ) :
    ∃ x : Fin m → ℤ, (∀ j, ∑ i, x i * R i j = ∑ i, y i * R i j) ∧
      ∀ i, |x i| ≤ ℓ ^ E * (1 + ∑ j, |∑ i, y i * R i j| + m * ℓ ^ (E + 1)) := by
  classical
  obtain ⟨n, r0, S, hS, hdet, hspan⟩ := exists_rowBasis R
  set M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => R (r0 i) (S j) with hMdef
  set D := M.det with hD
  have hnE : n ≤ E := by simpa using Fintype.card_le_of_injective S hS
  have hDle : |D| ≤ ℓ ^ E :=
    (abs_det_le_pow R r0 S hS hR).trans (pow_le_pow_right₀ hℓ hnE)
  have hD1 : 1 ≤ |D| := Int.one_le_abs hdet
  -- `D R_i` lies in the integer span of the basis rows
  have hq : ∀ i, ∃ qi : Fin n → ℤ, ∀ j, D * R i j = ∑ t, qi t * R (r0 t) j := fun i => by
    obtain ⟨qi, h1, -⟩ := cramer_rows R r0 S hS hℓ hR (R i) (hspan i)
    exact ⟨qi, h1⟩
  choose qi hqi using hq
  set v : Fin E → ℤ := fun j => ∑ i, y i * R i j with hv
  set ρ : Fin m → ℤ := fun i => y i % D
  set z : Fin m → ℤ := fun i => y i / D
  have hy : ∀ i, y i = D * z i + ρ i := fun i => by
    have := Int.emod_def (y i) D; simp only [ρ, z]; linarith
  -- the remainder `u = v - Σ ρ_i R_i` and its coefficients on the basis rows
  set u : Fin E → ℤ := fun j => v j - ∑ i, ρ i * R i j with hu
  set c' : Fin n → ℤ := fun t => ∑ i, z i * qi i t
  have hu' : ∀ j, u j = ∑ t, c' t * R (r0 t) j := by
    intro j
    simp only [hu, hv, c']
    have : ∀ i, y i * R i j - ρ i * R i j = z i * (D * R i j) := fun i => by rw [hy i]; ring
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ => this i]
    simp only [hqi, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => by ring
  have hus : castV u ∈ Submodule.span ℚ (Set.range fun t => castV (R (r0 t))) := by
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun t => (c' t : ℚ), funext fun j => ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, castV, hu' j]
    push_cast; rfl
  obtain ⟨qu, hqu1, hqu2⟩ := cramer_rows R r0 S hS hℓ hR u hus
  -- independence: `D c'_t = qu_t`
  have hind : ∀ t, D * c' t = qu t := by
    intro t
    have := eq_zero_of_det_ne_zero M hdet (fun t => D * c' t - qu t) (fun j => by
      have h1 := hqu1 (S j)
      have h2 := hu' (S j)
      simp only [hMdef, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
      rw [← h1, h2, Finset.mul_sum]
      exact sub_eq_zero.2 (Finset.sum_congr rfl fun t _ => by ring)) t
    linarith
  have hc' : ∀ t, |c' t| ≤ ℓ ^ E * ∑ j, |u j| := by
    intro t
    have h1 : |c' t| ≤ |qu t| := by
      rw [← hind t, abs_mul]; nlinarith [abs_nonneg (c' t)]
    refine h1.trans ((hqu2 t).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hℓ hnE)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  -- the norm of `u`
  have hρ : ∀ i, |ρ i| ≤ ℓ ^ E := fun i => by
    have h0 : 0 ≤ ρ i := Int.emod_nonneg _ hdet
    have h1 : ρ i < |D| := by
      have := Int.emod_lt (y i) hdet; rwa [Int.natCast_natAbs] at this
    rw [abs_of_nonneg h0]; linarith
  have hun : ∑ j, |u j| ≤ ∑ j, |v j| + m * ℓ ^ E * ℓ := by
    calc ∑ j, |u j| ≤ ∑ j, (|v j| + ∑ i, |ρ i| * |R i j|) := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun i _ => abs_mul _ _
      _ = ∑ j, |v j| + ∑ i, |ρ i| * ∑ j, |R i j| := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
          simp only [Finset.mul_sum]
      _ ≤ ∑ j, |v j| + ∑ _i : Fin m, ℓ ^ E * ℓ := by
          refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
          exact mul_le_mul (hρ i) (hR i) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (pow_nonneg (by omega) _)
      _ = ∑ j, |v j| + m * ℓ ^ E * ℓ := by simp [mul_assoc]
  -- the small coefficients
  refine ⟨fun i => ρ i + ∑ t, if r0 t = i then c' t else 0, fun j => ?_, fun i => ?_⟩
  · simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm (f := fun i t => if r0 t = i then c' t * R i j else 0)]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← hu' j]
    simp only [hu, hv]; ring
  · -- the basis rows are distinct, so at most one term of the sum is not zero
    have hinj : Function.Injective r0 := by
      intro t t' htt
      by_contra hne
      apply hdet
      refine Matrix.det_zero_of_row_eq hne ?_
      funext j
      simp only [hMdef, Matrix.of_apply, htt]
    have h1 : |∑ t, if r0 t = i then c' t else 0| ≤ ℓ ^ E * ∑ j, |u j| := by
      by_cases hi : ∃ t, r0 t = i
      · obtain ⟨t, rfl⟩ := hi
        rw [Finset.sum_eq_single t (fun t' _ ht' => ite_eq_right fun h => ht' (hinj h))
          (fun h => absurd (Finset.mem_univ t) h), ite_eq_left rfl]
        exact hc' t
      · push Not at hi
        simp only [hi, ite_false, Finset.sum_const_zero, abs_zero]
        exact mul_nonneg (pow_nonneg (by omega) _) (Finset.sum_nonneg fun j _ => abs_nonneg _)
    have hE0 : (0 : ℤ) ≤ ℓ ^ E := pow_nonneg (by omega) _
    calc |ρ i + ∑ t, if r0 t = i then c' t else 0| ≤ |ρ i| + |∑ t, if r0 t = i then c' t else 0| :=
          abs_add_le _ _
      _ ≤ ℓ ^ E + ℓ ^ E * ∑ j, |u j| := add_le_add (hρ i) h1
      _ ≤ ℓ ^ E + ℓ ^ E * (∑ j, |v j| + m * ℓ ^ E * ℓ) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hun hE0)
      _ = ℓ ^ E * (1 + ∑ j, |v j| + m * ℓ ^ (E + 1)) := by ring

/-- **Lemma 44.6 (small coefficients).** Let `N` integer vectors `v i` with `K` entries be given,
the absolute values of the entries of each having a sum at most `s`, where `s ≥ 1`, and let `u` be
an integer combination of them, the absolute values of whose entries have the sum `‖u‖`. Then
`u = ∑ x_i v_i` with integers `x_i` of absolute value at most `s^K (1 + ‖u‖ + N s^(K+1))`. -/
theorem small_coefficients_sharp {K N : ℕ} (v : Fin N → Fin K → ℤ) {s : ℤ} (hs : 1 ≤ s)
    (hv : ∀ i, ∑ j, |v i j| ≤ s) {u : Fin K → ℤ} (hu : ∃ y : Fin N → ℤ, u = ∑ i, y i • v i) :
    ∃ x : Fin N → ℤ, u = ∑ i, x i • v i ∧
      ∀ i, |x i| ≤ s ^ K * (1 + ∑ j, |u j| + N * s ^ (K + 1)) := by
  obtain ⟨y, rfl⟩ := hu
  obtain ⟨x, hx, hb⟩ := exists_small_coeffs_sharp v hs hv y
  have e : ∀ j, (∑ i, y i • v i) j = ∑ i, y i * v i j := fun j => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨x, funext fun j => ?_, fun i => ?_⟩
  · rw [e j, ← hx j]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  · simp only [e]
    exact hb i

/-- **Lemma 44.6 (small coefficients)**, for a real bound `s ≥ 1`: the coefficients have absolute
value at most `s^K (1 + ‖u‖ + N s^(K+1))`. -/
theorem small_coefficients_sharp_real {K N : ℕ} (v : Fin N → Fin K → ℤ) {s : ℝ} (hs : 1 ≤ s)
    (hv : ∀ i, ((∑ j, |v i j| : ℤ) : ℝ) ≤ s) {u : Fin K → ℤ}
    (hu : ∃ y : Fin N → ℤ, u = ∑ i, y i • v i) :
    ∃ x : Fin N → ℤ, u = ∑ i, x i • v i ∧
      ∀ i, ((|x i| : ℤ) : ℝ) ≤ s ^ K * (1 + ((∑ j, |u j| : ℤ) : ℝ) + N * s ^ (K + 1)) := by
  set m : ℤ := ⌊s⌋ with hm
  have hm1 : 1 ≤ m := Int.le_floor.2 (by simpa using hs)
  have hms : (m : ℝ) ≤ s := Int.floor_le s
  have hv' : ∀ i, ∑ j, |v i j| ≤ m := fun i => Int.le_floor.2 (hv i)
  obtain ⟨x, hx, hb⟩ := small_coefficients_sharp v hm1 hv' hu
  refine ⟨x, hx, fun i => ?_⟩
  have h1 : ((|x i| : ℤ) : ℝ) ≤ ((m ^ K * (1 + ∑ j, |u j| + N * m ^ (K + 1)) : ℤ) : ℝ) := by
    exact_mod_cast hb i
  have hm0 : (0 : ℝ) ≤ m := by exact_mod_cast (show (0 : ℤ) ≤ m by omega)
  have hu0 : (0 : ℝ) ≤ ((∑ j, |u j| : ℤ) : ℝ) := by
    exact_mod_cast Finset.sum_nonneg fun j _ => abs_nonneg (u j)
  push_cast at h1 hu0 ⊢
  refine h1.trans ?_
  gcongr

end SymPlGH.Decision.Loops
