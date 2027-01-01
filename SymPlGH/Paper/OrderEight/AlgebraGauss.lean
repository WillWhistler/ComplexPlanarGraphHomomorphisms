module

public import SymPlGH.Paper.OrderEight.Defs

/-!
# Gauss sums of phases of degree two over `𝔽₂`

Powers `i ^ k` for `k ∈ ℤ/4`, the value set `{0} ∪ {u (1 + i)^k : u⁴ = 1}` in `ℚ(i)`, and the
standard lemma: if a function `ψ` on a finite vector space over `𝔽₂` with values in `ℤ/4` has
vanishing third differences, then `∑ i^ψ` lies in the value set. Since `(1 + i)^2 = 2i`, this
is the set `{0} ∪ {u 2^(k/2) : u⁸ = 1}` met by `ℚ(i)`.

The proof is by induction on the dimension. Pick a nonzero vector `a` and a hyperplane `T`
missing it. On `T` the difference `ψ(t + a) - ψ(t)` is affine with linear part in `{0, 2}`,
say `D₀ + 2 μ(t)`. If `D₀` is even, the pair sum `1 + i^(D₀ + 2μ)` is `2` on an affine
hyperplane of `T` (or on all of `T`) and `0` elsewhere; if `D₀` is odd it is
`(1 + i^D₀) i^(-D₀ μ)`, and `ψ - D₀ μ` again has vanishing third differences.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEight

open scoped Classical

/-! ### Powers of `i` -/

theorem gaussI_pow_four : gaussI ^ 4 = 1 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, gaussI_sq]; norm_num

theorem gaussI_pow_mod (n : ℕ) : gaussI ^ (n % 4) = gaussI ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, gaussI_pow_four, one_pow, one_mul]

theorem ipow_add (a b : ZMod 4) : ipow (a + b) = ipow a * ipow b := by
  unfold ipow
  rw [ZMod.val_add, gaussI_pow_mod, pow_add]

@[simp] theorem ipow_zero : ipow 0 = 1 := by simp [ipow]

theorem ipow_one : ipow 1 = gaussI := by
  have : (1 : ZMod 4).val = 1 := rfl
  simp only [ipow, this, pow_one]

theorem ipow_two : ipow 2 = -1 := by
  have : (2 : ZMod 4).val = 2 := rfl
  simp only [ipow, this, gaussI_sq]

theorem ipow_three : ipow 3 = -gaussI := by
  have : (3 : ZMod 4).val = 3 := rfl
  rw [ipow, this, show gaussI ^ 3 = gaussI ^ 2 * gaussI by ring, gaussI_sq]; ring

theorem ipow_cases (k : ZMod 4) :
    ipow k = 1 ∨ ipow k = gaussI ∨ ipow k = -1 ∨ ipow k = -gaussI := by
  fin_cases k
  · exact Or.inl ipow_zero
  · exact Or.inr (Or.inl ipow_one)
  · exact Or.inr (Or.inr (Or.inl ipow_two))
  · exact Or.inr (Or.inr (Or.inr ipow_three))

theorem ipow_pow_four (k : ZMod 4) : ipow k ^ 4 = 1 := by
  rcases ipow_cases k with h | h | h | h <;> rw [h]
  · simp
  · exact gaussI_pow_four
  · norm_num
  · rw [neg_pow, gaussI_pow_four]; norm_num

theorem ipow_ne_zero (k : ZMod 4) : ipow k ≠ 0 := by
  intro h
  have := ipow_pow_four k
  rw [h] at this
  norm_num at this

open QuadraticAlgebra in
theorem star_gaussI : star gaussI = -gaussI := by
  ext <;> simp

theorem ipow_neg (k : ZMod 4) : ipow (-k) = star (ipow k) := by
  fin_cases k
  · change ipow 0 = star (ipow 0)
    simp
  · change ipow 3 = star (ipow 1)
    rw [ipow_three, ipow_one, star_gaussI]
  · change ipow 2 = star (ipow 2)
    rw [ipow_two]; simp
  · change ipow 1 = star (ipow 3)
    rw [ipow_three, ipow_one, star_neg, star_gaussI, neg_neg]

theorem eq_of_add_eq_zero₂ {a b : ZMod 2} (h : a + b = 0) : b = a := by
  revert a b; decide

/-- `2 b` in `ℤ/4` for a bit `b`: an additive map `𝔽₂ → ℤ/4`. -/
def twice (b : ZMod 2) : ZMod 4 := 2 * lift b

theorem twice_add (a b : ZMod 2) : twice (a + b) = twice a + twice b := by
  revert a b; decide

@[simp] theorem twice_zero : twice 0 = 0 := by decide

theorem twice_injective (a b : ZMod 2) (h : twice a = twice b) : a = b := by
  revert a b; decide

/-- The bit `k / 2` of an element `k ∈ ℤ/4`. -/
def half (k : ZMod 4) : ZMod 2 := ((k.val / 2 : ℕ) : ZMod 2)

theorem twice_half {k : ZMod 4} (h : k + k = 0) : twice (half k) = k := by
  revert k; decide

theorem half_add {k l : ZMod 4} (hk : k + k = 0) (hl : l + l = 0) :
    half (k + l) = half k + half l := by
  revert k l; decide

theorem ipow_twice (b : ZMod 2) : ipow (twice b) = if b = 0 then 1 else -1 := by
  fin_cases b
  · change ipow (twice 0) = if (0 : ZMod 2) = 0 then 1 else -1
    rw [twice_zero]; simp
  · change ipow 2 = -1
    exact ipow_two

/-! ### The value set in `ℚ(i)` -/

/-- The value set `{0} ∪ {u (1 + i)^k : u⁴ = 1, k ≥ 0}` in `ℚ(i)`. -/
def IsGaussValue (z : GaussianRat) : Prop :=
  z = 0 ∨ ∃ (u : GaussianRat) (k : ℕ), u ^ 4 = 1 ∧ z = u * (1 + gaussI) ^ k

theorem IsGaussValue.zero : IsGaussValue 0 := Or.inl rfl

theorem isGaussValue_ipow (k : ZMod 4) : IsGaussValue (ipow k) :=
  Or.inr ⟨ipow k, 0, ipow_pow_four k, by simp⟩

theorem IsGaussValue.mul {z w : GaussianRat} (hz : IsGaussValue z) (hw : IsGaussValue w) :
    IsGaussValue (z * w) := by
  rcases hz with rfl | ⟨u, k, hu, rfl⟩
  · simp [IsGaussValue]
  rcases hw with rfl | ⟨v, l, hv, rfl⟩
  · simp [IsGaussValue]
  exact Or.inr ⟨u * v, k + l, by rw [mul_pow, hu, hv, one_mul], by ring⟩

theorem IsGaussValue.one_add_gaussI : IsGaussValue (1 + gaussI) :=
  Or.inr ⟨1, 1, by norm_num, by ring⟩

theorem IsGaussValue.two : IsGaussValue 2 := by
  refine Or.inr ⟨-gaussI, 2, ?_, ?_⟩
  · rw [neg_pow, gaussI_pow_four]; norm_num
  · have h := gaussI_sq
    linear_combination (2 + gaussI) * h

theorem IsGaussValue.pow_two (n : ℕ) : IsGaussValue (2 ^ n) := by
  induction n with
  | zero => simpa using isGaussValue_ipow 0
  | succ n ih => rw [pow_succ]; exact ih.mul IsGaussValue.two

theorem IsGaussValue.natCast_pow_two (n : ℕ) : IsGaussValue ((2 ^ n : ℕ) : GaussianRat) := by
  push_cast; exact IsGaussValue.pow_two n

theorem IsGaussValue.conj {z : GaussianRat} (hz : IsGaussValue z) : IsGaussValue (star z) := by
  rcases hz with rfl | ⟨u, k, hu, rfl⟩
  · simp [IsGaussValue]
  have hs : star (1 + gaussI) = -gaussI * (1 + gaussI) := by
    rw [star_add, star_one, star_gaussI]
    have h := gaussI_sq
    linear_combination h
  refine Or.inr ⟨star u * (-gaussI) ^ k, k, ?_, ?_⟩
  · rw [mul_pow, ← pow_mul, mul_comm k 4, pow_mul, neg_pow, gaussI_pow_four, ← star_pow, hu]
    norm_num
  · rw [star_mul, star_pow, hs, mul_pow]; ring

/-! ### Third differences -/

section Third

variable {W : Type}

/-- The third difference `∑_{T ⊆ {a,b,c}} (-1)^(|T|+1) φ(x + y_T)`. -/
def thirdDiff [AddCommGroup W] (φ : W → ZMod 4) (x a b c : W) : ZMod 4 :=
  φ (x + a + b + c) - φ (x + a + b) - φ (x + a + c) - φ (x + b + c) + φ (x + a) + φ (x + b) +
    φ (x + c) - φ x

theorem self_add_self [AddCommGroup W] [Module (ZMod 2) W] (w : W) : w + w = 0 := by
  rw [← two_smul (ZMod 2) w, show (2 : ZMod 2) = 0 from rfl, zero_smul]

/-- Restricting to an affine subspace `x₀ + T` keeps vanishing third differences. -/
theorem thirdDiff_restrict [AddCommGroup W] [Module (ZMod 2) W] (T : Submodule (ZMod 2) W)
    (x₀ : W) (φ : W → ZMod 4) (x a b c : T) :
    thirdDiff (fun t : T => φ (x₀ + t)) x a b c = thirdDiff φ (x₀ + x) a b c := by
  simp only [thirdDiff, Submodule.coe_add, add_assoc]

theorem lift_thirdDiff (p q r s : ZMod 2) :
    lift (p + q + r + s) - lift (p + q + r) - lift (p + q + s) - lift (p + r + s) +
      lift (p + q) + lift (p + r) + lift (p + s) - lift p = 0 := by
  revert p q r s; decide

/-- A linear functional read as `0, 1 ∈ ℤ/4` has vanishing third differences. -/
theorem thirdDiff_lift_linear [AddCommGroup W] [Module (ZMod 2) W] (μ : W →ₗ[ZMod 2] ZMod 2)
    (x a b c : W) : thirdDiff (fun w => lift (μ w)) x a b c = 0 := by
  simp only [thirdDiff, map_add]
  exact lift_thirdDiff _ _ _ _

private theorem pair_split [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]
    (χ : W →ₗ[ZMod 2] ZMod 2) (a : W) (ha : χ a = 1) (f : W → GaussianRat) :
    ∑ w, f w = ∑ t : LinearMap.ker χ, (f t + f (t + a)) := by
  let e : LinearMap.ker χ × ZMod 2 ≃ W :=
    { toFun := fun p => (p.1 : W) + p.2 • a
      invFun := fun w => (⟨w - χ w • a, by simp [ha]⟩, χ w)
      left_inv := by
        rintro ⟨⟨t, ht⟩, c⟩
        have ht' : χ t = 0 := ht
        ext
        · simp [ht', ha]
        · simp [ht', ha]
      right_inv := by intro w; simp }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  change ∑ y : Fin 2, f (e (t, y)) = _
  rw [Fin.sum_univ_two]
  show f (↑t + (0 : ZMod 2) • a) + f (↑t + (1 : ZMod 2) • a) = _
  rw [zero_smul, one_smul, add_zero]

private theorem odd_pair (D : ZMod 4) (hD : D = 1 ∨ D = 3) (m : ZMod 2) :
    1 + ipow (D + twice m) = (1 + ipow D) * ipow (-(D * lift m)) := by
  rcases hD with rfl | rfl <;> fin_cases m
  · change 1 + ipow 1 = (1 + ipow 1) * ipow 0
    simp
  · change 1 + ipow 3 = (1 + ipow 1) * ipow 3
    rw [ipow_three, ipow_one]
    have h := gaussI_sq
    linear_combination h
  · change 1 + ipow 3 = (1 + ipow 3) * ipow 0
    simp
  · change 1 + ipow 1 = (1 + ipow 3) * ipow 1
    rw [ipow_three, ipow_one]
    have h := gaussI_sq
    linear_combination h

private theorem odd_factor (D : ZMod 4) (hD : D = 1 ∨ D = 3) : IsGaussValue (1 + ipow D) := by
  rcases hD with rfl | rfl
  · rw [ipow_one]; exact IsGaussValue.one_add_gaussI
  · rw [ipow_three]
    have : 1 + -gaussI = ipow 3 * (1 + gaussI) := by
      rw [ipow_three]
      have h := gaussI_sq
      linear_combination h
    rw [this]
    exact (isGaussValue_ipow 3).mul IsGaussValue.one_add_gaussI

/-- **Gauss sums of phases with vanishing third differences.** For a function `φ` with values
in `ℤ/4` on a finite vector space over `𝔽₂` all of whose third differences vanish,
`∑ i^φ ∈ {0} ∪ {u (1 + i)^k : u⁴ = 1}`. -/
theorem gaussSum_isGaussValue : ∀ (n : ℕ) (W : Type) [AddCommGroup W] [Module (ZMod 2) W]
    [Fintype W], Fintype.card W = n → ∀ φ : W → ZMod 4,
      (∀ x a b c, thirdDiff φ x a b c = 0) → IsGaussValue (∑ w, ipow (φ w)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W _ _ _ hcard φ hφ
  by_cases hW : ∃ a : W, a ≠ 0
  swap
  · push Not at hW
    rw [Fintype.sum_eq_single 0 fun w hw => absurd (hW w) hw]
    exact isGaussValue_ipow _
  obtain ⟨a, ha⟩ := hW
  obtain ⟨χ, hχ⟩ : ∃ χ : Module.Dual (ZMod 2) W, χ a ≠ 0 := by
    by_contra h
    push Not at h
    exact ha ((Module.forall_dual_apply_eq_zero_iff (ZMod 2) a).mp h)
  have hχa : χ a = 1 := by revert hχ; generalize χ a = z; revert z; decide
  set T := LinearMap.ker χ
  have hT : Fintype.card T < n := by
    rw [← hcard]
    exact Fintype.card_subtype_lt (p := (· ∈ T)) (x := a) (by simp [T, hχa])
  rw [pair_split χ a hχa]
  -- the difference along `a`, affine on `T`
  let D : T → ZMod 4 := fun t => φ (t + a) - φ t
  let lam : T → ZMod 4 := fun t => D t - D 0
  have lam_add : ∀ s t, lam (s + t) = lam s + lam t := by
    intro s t
    have key := hφ 0 a s t
    simp only [thirdDiff, zero_add] at key
    simp only [lam, D, Submodule.coe_add, Submodule.coe_zero, zero_add]
    rw [show (s : W) + t + a = a + s + t by abel, show (s : W) + a = a + s by abel,
      show (t : W) + a = a + t by abel, show ((s : W) + t) = s + t from rfl]
    linear_combination key
  have lam_two : ∀ t, lam t + lam t = 0 := by
    intro t
    rw [← lam_add, self_add_self]
    simp [lam]
  let μ : T →ₗ[ZMod 2] ZMod 2 :=
    AddMonoidHom.toZModLinearMap 2
      { toFun := fun t => half (lam t)
        map_zero' := by simp [lam, half]
        map_add' := fun s t => by
          rw [lam_add, half_add (lam_two s) (lam_two t)] }
  have hμ : ∀ t, D t = D 0 + twice (μ t) := by
    intro t
    change D t = D 0 + twice (half (lam t))
    rw [twice_half (lam_two t)]
    simp [lam]
  have pair : ∀ t : T, ipow (φ t) + ipow (φ (t + a)) =
      ipow (φ t) * (1 + ipow (D 0 + twice (μ t))) := by
    intro t
    rw [← hμ t, mul_add, mul_one, ← ipow_add]
    simp [D]
  simp only [pair]
  -- the two cases for `D 0`
  have hcases : (∃ d, D 0 = twice d) ∨ (D 0 = 1 ∨ D 0 = 3) := by
    generalize D 0 = z
    revert z; decide
  rcases hcases with ⟨d, hd⟩ | hodd
  · -- even: twice the sum over `μ = d`
    have h2 : ∀ t : T, 1 + ipow (D 0 + twice (μ t)) = if μ t = d then 2 else 0 := by
      intro t
      rw [hd, ← twice_add, ipow_twice]
      by_cases h : μ t = d
      · simp [h, self_add_self d]; norm_num
      · have : d + μ t ≠ 0 := fun h' => h (eq_of_add_eq_zero₂ h')
        simp [h, this]
    simp only [h2, mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    by_cases hne : ∃ t₁ : T, μ t₁ = d
    · obtain ⟨t₁, ht₁⟩ := hne
      let K := LinearMap.ker μ
      have hK : Fintype.card K < n :=
        lt_of_le_of_lt (Fintype.card_subtype_le _) hT
      have hsum : ∑ t ∈ Finset.univ.filter (fun t : T => μ t = d), ipow (φ t) * 2 =
          2 * ∑ k : K, ipow (φ ((t₁ + k : T) : W)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij' (fun t ht => ⟨t - t₁, by
            simp only [K, LinearMap.mem_ker, map_sub, ht₁, (Finset.mem_filter.mp ht).2, sub_self]⟩)
          (fun k _ => t₁ + k) ?_ ?_ ?_ ?_ ?_
        · intro t _; simp
        · intro k _
          have hk : μ k = 0 := k.2
          simp [map_add, hk, ht₁]
        · intro t _; simp
        · intro k _; ext; simp
        · intro t _; simp [mul_comm]
      rw [hsum]
      refine IsGaussValue.two.mul ?_
      have := ih _ hK K rfl (fun k : K => φ ((t₁ + k : T) : W)) fun x b c e => by
        have := thirdDiff_restrict T (t₁ : W) φ ((x : T)) b c e
        simp only [Submodule.coe_add] at this ⊢
        rw [show (fun k : K => φ (↑t₁ + ↑↑k)) = (fun s : T => φ (↑t₁ + ↑s)) ∘ Subtype.val
          from rfl]
        have h' : thirdDiff ((fun s : T => φ (↑t₁ + ↑s)) ∘ Subtype.val) x b c e =
            thirdDiff (fun s : T => φ (↑t₁ + ↑s)) (x : T) b c e := by
          simp only [thirdDiff, Function.comp_apply, Submodule.coe_add]
        rw [h', this]
        exact hφ _ _ _ _
      simpa only [Submodule.coe_add] using this
    · push Not at hne
      rw [Finset.filter_false_of_mem fun t _ => hne t, Finset.sum_empty]
      exact IsGaussValue.zero
  · -- odd: a factor `1 + i^D₀` and a new phase on `T`
    simp only [odd_pair (D 0) hodd]
    have hre : ∀ x : T, ipow (φ x) * ((1 + ipow (D 0)) * ipow (-(D 0 * lift (μ x)))) =
        (1 + ipow (D 0)) * ipow (φ x + -(D 0 * lift (μ x))) := by
      intro x; rw [ipow_add]; ring
    simp only [hre, ← Finset.mul_sum]
    refine (odd_factor _ hodd).mul ?_
    refine ih _ hT T rfl (fun t => φ t + -(D 0 * lift (μ t))) fun x b c e => ?_
    have h1 := hφ x b c e
    have h2 := thirdDiff_lift_linear μ x b c e
    simp only [thirdDiff, Submodule.coe_add] at h1 h2 ⊢
    linear_combination h1 - D 0 * h2

end Third

end SymPlGH.Paper.OrderEight
