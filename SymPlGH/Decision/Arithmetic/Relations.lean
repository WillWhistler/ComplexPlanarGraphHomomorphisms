module

public import SymPlGH.Decision.Residue
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Int

/-!
# The relations in a finite box generate all relations

See Section 40. Let `a₁, …, aₙ` be nonzero elements of a number field `K` of degree
at most `d`, and let `D ≤ M` be positive integers such that every
`D aᵢ^{±1}` is an algebraic integer of house at most `M`. With
`C = Mⁿ` and `H = (2C + 1)^d`, every integer relation `a^b = 1` is an
integer combination of relations in the box `[-H, H]ⁿ`
(`mem_span_boxRels`).

Proof, by induction on `∑ |bᵢ|`. If `m = max |bᵢ| > H`, put
`uᵢ(t) = sgn(bᵢ) ⌊t |bᵢ| / m⌋` and `x_t = a^{u(t)}` for `0 ≤ t < m`. Then
`x_t^m = a^{e(t)}` with `e(t) = m u(t) - t b` and `|eᵢ(t)| < m`, so
`(Dⁿ x_t)^m` is a product of `nm` factors `D aᵢ^{±1}` or `D`, an algebraic
integer of house at most `C^m` (`small_pow_rel`). `repeatLongRoot` gives
`t < t'` with `x_t = x_{t'}`; then `v = u(t') - u(t)` and `b - v` are
relations, coordinatewise of the sign of `b` and at most `|b|`, and both
are nonzero at a coordinate where `|bᵢ| = m`. Both have smaller `∑ |·|`.
-/

@[expose] public section

namespace SymPlGH.Decision.Arithmetic

open NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The house is at most `r` iff every conjugate has modulus at most `r`. -/
theorem house_le_iff {α : K} {r : ℝ} (hr : 0 ≤ r) :
    house α ≤ r ↔ ∀ φ : K →+* ℂ, ‖φ α‖ ≤ r := by
  rw [house_eq_sup']
  lift r to NNReal using hr
  rw [NNReal.coe_le_coe, Finset.sup'_le_iff]
  simp only [Finset.mem_univ, true_implies, ← NNReal.coe_le_coe, coe_nnNorm]

/-- The house of `1` is at most `1`. -/
theorem house_one_le : house (1 : K) ≤ 1 :=
  (house_le_iff zero_le_one).2 fun φ => by simp

/-- Integral with house at most `M`. -/
def Small (M : ℝ) (x : K) : Prop := IsIntegral ℤ x ∧ house x ≤ M

/-- Smallness is multiplicative: if `x` is `M`-small and `y` is `M'`-small, with `0 ≤ M`, then `x *
    y` is `M * M'`-small. -/
theorem Small.mul {M M' : ℝ} {x y : K} (hx : Small M x) (hy : Small M' y) (hM : 0 ≤ M) :
    Small (M * M') (x * y) :=
  ⟨hx.1.mul hy.1, (house_mul_le x y).trans
    (mul_le_mul hx.2 hy.2 (house_nonneg _) hM)⟩

/-- If `x` is `M`-small then `x ^ k` is `M ^ k`-small. -/
theorem Small.pow {M : ℝ} {x : K} (hx : Small M x) (k : ℕ) : Small (M ^ k) (x ^ k) :=
  ⟨hx.1.pow k, (house_pow x k).le.trans (pow_le_pow_left₀ (house_nonneg x) hx.2 k)⟩

/-- The number `1` is `1`-small. -/
theorem small_one : Small (1 : ℝ) (1 : K) := ⟨isIntegral_one, house_one_le⟩

/-- A finite product of small numbers is small for the product of the bounds. -/
theorem small_prod {ι : Type*} (s : Finset ι) (f : ι → K) (M : ι → ℝ) (hM : ∀ i, 0 ≤ M i)
    (h : ∀ i ∈ s, Small (M i) (f i)) : Small (∏ i ∈ s, M i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using small_one
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact (h j (by simp)).mul (ih fun i hi => h i (by simp [hi])) (hM j)

/-- An integer relation. -/
def IsRel {n : ℕ} (a : Fin n → K) (b : Fin n → ℤ) : Prop := ∏ i, a i ^ b i = 1

/-- The relations in the box `[-H, H]ⁿ`. -/
def boxRels {n : ℕ} (a : Fin n → K) (H : ℕ) : Set (Fin n → ℤ) :=
  {v | (∀ i, |v i| ≤ H) ∧ IsRel a v}

variable {n : ℕ} {a : Fin n → K}

omit [NumberField K] in
/-- For nonzero `aᵢ`, the product `∏ aᵢ ^ (bᵢ + cᵢ)` is the product of `∏ aᵢ ^ bᵢ` and `∏ aᵢ ^ cᵢ`. -/
theorem prod_zpow_add (b c : Fin n → ℤ) (ha : ∀ i, a i ≠ 0) :
    ∏ i, a i ^ (b i + c i) = (∏ i, a i ^ b i) * ∏ i, a i ^ c i := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (ha i) _ _

omit [NumberField K] in
/-- For nonzero `aᵢ`, the product `∏ aᵢ ^ (bᵢ - cᵢ)` is the quotient of `∏ aᵢ ^ bᵢ` by `∏ aᵢ ^ cᵢ`. -/
theorem prod_zpow_sub (b c : Fin n → ℤ) (ha : ∀ i, a i ≠ 0) :
    ∏ i, a i ^ (b i - c i) = (∏ i, a i ^ b i) / ∏ i, a i ^ c i := by
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_sub₀ (ha i) _ _

omit [NumberField K] in
/-- For nonzero `aᵢ`, every product of integer powers `∏ aᵢ ^ bᵢ` is nonzero. -/
theorem prod_zpow_ne_zero (b : Fin n → ℤ) (ha : ∀ i, a i ≠ 0) : ∏ i, a i ^ b i ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (ha i)

/-- The sign `±1` of an integer, `1` at zero. -/
def sgn1 (z : ℤ) : ℤ := if 0 ≤ z then 1 else -1

/-- An integer is its sign times its absolute value. -/
theorem sgn1_mul_natAbs (z : ℤ) : sgn1 z * z.natAbs = z := by
  unfold sgn1
  split_ifs with h
  · simp [abs_of_nonneg h]
  · push Not at h; rw [Int.natCast_natAbs, abs_of_neg h]; ring

/-- A product of powers of total degree `S ≤ N`, scaled by `D^N`, is small. -/
theorem small_scaled {D M N : ℕ} (hDM : D ≤ M)
    (hint : ∀ i, Small (M : ℝ) ((D : K) * a i ^ sgn1 1) ∧ Small (M : ℝ) ((D : K) * a i ^ sgn1 (-1)))
    (e : Fin n → ℤ) (hS : ∑ i, (e i).natAbs ≤ N) :
    Small ((M : ℝ) ^ N) ((D : K) ^ N * ∏ i, a i ^ e i) := by
  have hsmall : ∀ i, Small (M : ℝ) ((D : K) * a i ^ sgn1 (e i)) := by
    intro i
    unfold sgn1
    split_ifs with h
    · simpa [sgn1] using (hint i).1
    · simpa [sgn1] using (hint i).2
  have hprod := small_prod Finset.univ (fun i => ((D : K) * a i ^ sgn1 (e i)) ^ (e i).natAbs)
    (fun i => (M : ℝ) ^ (e i).natAbs) (fun _ => by positivity)
    fun i _ => (hsmall i).pow _
  set S := ∑ i, (e i).natAbs
  have hDs : Small (M : ℝ) (D : K) := by
    refine ⟨?_, ?_⟩
    · have := (isIntegral_algebraMap (R := ℤ) (A := K) (x := (D : ℤ)))
      simpa using this
    · have := house_nat_mul (1 : K) D
      rw [mul_one] at this
      rw [this]
      calc (D : ℝ) * house (1 : K) ≤ D * 1 :=
            mul_le_mul_of_nonneg_left house_one_le (Nat.cast_nonneg _)
        _ ≤ M := by rw [mul_one]; exact_mod_cast hDM
  have hpowD := hDs.pow (N - S)
  have key : (D : K) ^ N * ∏ i, a i ^ e i =
      (D : K) ^ (N - S) * ∏ i, ((D : K) * a i ^ sgn1 (e i)) ^ (e i).natAbs := by
    have h1 : ∀ i, ((D : K) * a i ^ sgn1 (e i)) ^ (e i).natAbs =
        (D : K) ^ (e i).natAbs * a i ^ e i := by
      intro i
      rw [mul_pow, ← zpow_natCast (a i ^ sgn1 (e i)), ← zpow_mul, sgn1_mul_natAbs]
    simp_rw [h1]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel hS]
  rw [key]
  have := hpowD.mul hprod (by positivity)
  rw [Finset.prod_pow_eq_pow_sum, ← pow_add, Nat.sub_add_cancel hS] at this
  exact this

/-- Multiplying by the sign does not change the absolute value. -/
theorem natAbs_sgn1_mul (z : ℤ) (k : ℤ) : (sgn1 z * k).natAbs = k.natAbs := by
  unfold sgn1; split_ifs <;> simp

/-- One coordinate of the splitting. -/
theorem coord_split (bi : ℤ) {m t t' : ℕ} (htt : t ≤ t') (ht' : t' < m) :
    t * bi.natAbs / m ≤ t' * bi.natAbs / m ∧ t' * bi.natAbs / m ≤ bi.natAbs ∧
      (sgn1 bi * (((t' * bi.natAbs / m : ℕ) : ℤ) - (t * bi.natAbs / m : ℕ))).natAbs +
        (bi - sgn1 bi * (((t' * bi.natAbs / m : ℕ) : ℤ) - (t * bi.natAbs / m : ℕ))).natAbs =
          bi.natAbs := by
  have hm0 : 0 < m := by omega
  have h1 : t * bi.natAbs / m ≤ t' * bi.natAbs / m :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ htt)
  have h2 : t' * bi.natAbs / m ≤ bi.natAbs :=
    Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ ht'.le)
  refine ⟨h1, h2, ?_⟩
  set k := t' * bi.natAbs / m - t * bi.natAbs / m
  have hk : (((t' * bi.natAbs / m : ℕ) : ℤ) - (t * bi.natAbs / m : ℕ)) = (k : ℤ) := by
    simp only [k]; push_cast [Nat.cast_sub h1]; ring
  have hkb : k ≤ bi.natAbs := (Nat.sub_le _ _).trans h2
  rw [hk, natAbs_sgn1_mul]
  have e : bi - sgn1 bi * (k : ℤ) = sgn1 bi * ((bi.natAbs : ℤ) - k) := by
    have := sgn1_mul_natAbs bi
    linear_combination -this
  rw [e, natAbs_sgn1_mul, show ((bi.natAbs : ℤ) - k) = ((bi.natAbs - k : ℕ) : ℤ) by
    push_cast [Nat.cast_sub hkb]; ring]
  simp only [Int.natAbs_natCast]
  omega

/-- **The box relations generate every relation** (for Theorem 40.1). -/
theorem mem_span_boxRels (ha : ∀ i, a i ≠ 0) {D M d : ℕ} (hD : 0 < D) (hDM : D ≤ M)
    (hd : Module.finrank ℚ K ≤ d)
    (hint : ∀ i, Small (M : ℝ) ((D : K) * a i ^ sgn1 1) ∧ Small (M : ℝ) ((D : K) * a i ^ sgn1 (-1)))
    (b : Fin n → ℤ) (hb : IsRel a b) :
    b ∈ Submodule.span ℤ (boxRels a ((2 * M ^ n + 1) ^ d)) := by
  set H := (2 * M ^ n + 1) ^ d
  suffices h : ∀ N, ∀ b : Fin n → ℤ, ∑ i, (b i).natAbs ≤ N → IsRel a b →
      b ∈ Submodule.span ℤ (boxRels a H) from h _ b le_rfl hb
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro b hbN hb
  by_cases hbox : ∀ i, |b i| ≤ H
  · exact Submodule.subset_span ⟨hbox, hb⟩
  push Not at hbox
  obtain ⟨i0, hi0⟩ := hbox
  set m := Finset.univ.sup fun i => (b i).natAbs
  have hle : ∀ i, (b i).natAbs ≤ m := fun i => Finset.le_sup (f := fun i => (b i).natAbs) (by simp)
  obtain ⟨i1, -, hi1⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i0, by simp⟩ fun i => (b i).natAbs
  have hHm : H < m := by
    have : (H : ℤ) < (b i0).natAbs := by rw [Int.natCast_natAbs]; exact hi0
    have := hle i0
    omega
  have hm0 : 0 < m := by omega
  -- the prefixes
  let u : ℕ → Fin n → ℤ := fun t i => sgn1 (b i) * ((t * (b i).natAbs / m : ℕ) : ℤ)
  let x : Fin m → K := fun t => ∏ i, a i ^ u t i
  have he : ∀ (t : ℕ) (i : Fin n), (m : ℤ) * u t i - t * b i =
      -(sgn1 (b i) * ((t * (b i).natAbs % m : ℕ) : ℤ)) := by
    intro t i
    have h' : ((t * (b i).natAbs : ℕ) : ℤ) =
        m * ((t * (b i).natAbs / m : ℕ) : ℤ) + ((t * (b i).natAbs % m : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod (t * (b i).natAbs) m).symm
    have hb := sgn1_mul_natAbs (b i)
    simp only [u]
    push_cast at h' hb ⊢
    linear_combination (-sgn1 (b i)) * h' + (t : ℤ) * hb
  have hsum : ∀ t : ℕ, ∑ i, ((m : ℤ) * u t i - t * b i).natAbs ≤ n * m := by
    intro t
    calc ∑ i, ((m : ℤ) * u t i - t * b i).natAbs ≤ ∑ _i : Fin n, m := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [he, Int.natAbs_neg, natAbs_sgn1_mul, Int.natAbs_natCast]
          exact (Nat.mod_lt _ hm0).le
      _ = n * m := by simp
  have hpowx : ∀ t : Fin m, x t ^ m = ∏ i, a i ^ ((m : ℤ) * u t i - t * b i) := by
    intro t
    rw [prod_zpow_sub _ _ ha]
    have h1 : ∏ i, a i ^ ((t : ℤ) * b i) = 1 := by
      have : ∀ i, a i ^ ((t : ℤ) * b i) = (a i ^ b i) ^ (t : ℕ) := fun i => by
        rw [mul_comm, zpow_mul, zpow_natCast]
      simp_rw [this]
      rw [Finset.prod_pow, hb, one_pow]
    have h2 : ∏ i, a i ^ ((m : ℤ) * u t i) = x t ^ m := by
      have : ∀ i, a i ^ ((m : ℤ) * u t i) = (a i ^ u t i) ^ m := fun i => by
        rw [mul_comm, zpow_mul, zpow_natCast]
      simp_rw [this]
      rw [Finset.prod_pow]
    rw [h1, div_one, h2]
  have hx : ∀ t, IsIntegral ℤ ((((D ^ n : ℕ) : K) * x t) ^ m) ∧
      house ((((D ^ n : ℕ) : K) * x t) ^ m) ≤ ((M ^ n : ℕ) : ℝ) ^ m := by
    intro t
    have hs := small_scaled (a := a) hDM hint _ (hsum t)
    have heq : (((D ^ n : ℕ) : K) * x t) ^ m =
        (D : K) ^ (n * m) * ∏ i, a i ^ ((m : ℤ) * u t i - t * b i) := by
      rw [mul_pow, hpowx, Nat.cast_pow, ← pow_mul]
    rw [heq]
    refine ⟨hs.1, hs.2.trans (le_of_eq ?_)⟩
    push_cast; rw [← pow_mul]
  have collide : ∀ t1 t2 : Fin m, (t1 : ℕ) < t2 → x t1 = x t2 →
      b ∈ Submodule.span ℤ (boxRels a H) := by
    intro t1 t2 hlt heq
    set v : Fin n → ℤ := fun i => u t2 i - u t1 i
    have hv : IsRel a v := by
      show ∏ i, a i ^ (u t2 i - u t1 i) = 1
      rw [prod_zpow_sub _ _ ha]
      change x t2 / x t1 = 1
      rw [← heq, div_self (prod_zpow_ne_zero _ ha)]
    have hbv : IsRel a (b - v) := by
      show ∏ i, a i ^ (b i - v i) = 1
      rw [prod_zpow_sub _ _ ha]
      rw [show ∏ i, a i ^ b i = 1 from hb, show ∏ i, a i ^ v i = 1 from hv, div_one]
    have hvi : ∀ i, v i = sgn1 (b i) *
        (((t2 * (b i).natAbs / m : ℕ) : ℤ) - (t1 * (b i).natAbs / m : ℕ)) := by
      intro i; simp only [v, u]; ring
    have hsplit : ∀ i, (v i).natAbs + ((b - v) i).natAbs = (b i).natAbs := by
      intro i
      rw [Pi.sub_apply, hvi]
      exact (coord_split (b i) hlt.le t2.isLt).2.2
    have hvi1 : (v i1).natAbs = t2 - t1 := by
      rw [hvi, natAbs_sgn1_mul, ← hi1, Nat.mul_div_cancel _ hm0, Nat.mul_div_cancel _ hm0,
        show ((t2 : ℕ) : ℤ) - (t1 : ℕ) = ((t2 - t1 : ℕ) : ℤ) by push_cast [Nat.cast_sub hlt.le]; ring,
        Int.natAbs_natCast]
    have hb1 := hsplit i1
    rw [hvi1, ← hi1] at hb1
    have ht2 := t2.isLt
    have hS : ∑ i, (v i).natAbs + ∑ i, ((b - v) i).natAbs = ∑ i, (b i).natAbs := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => hsplit i
    have h1 : 1 ≤ ∑ i, (v i).natAbs :=
      (show 1 ≤ (v i1).natAbs by rw [hvi1]; omega).trans
        (Finset.single_le_sum (f := fun i => (v i).natAbs) (fun i _ => Nat.zero_le _)
          (Finset.mem_univ i1))
    have h2 : 1 ≤ ∑ i, ((b - v) i).natAbs :=
      (show 1 ≤ ((b - v) i1).natAbs by omega).trans
        (Finset.single_le_sum (f := fun i => ((b - v) i).natAbs) (fun i _ => Nat.zero_le _)
          (Finset.mem_univ i1))
    have hvmem := ih _ (by omega) v le_rfl hv
    have hbvmem := ih _ (by omega) (b - v) le_rfl hbv
    have e : v + (b - v) = b := by abel
    rw [← e]
    exact Submodule.add_mem _ hvmem hbvmem
  obtain ⟨t, t', hne, heq⟩ := repeatLongRoot (C := M ^ n) (D := D ^ n) x hd (pow_pos hD n)
    hHm hx
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
  · exact collide t t' h heq
  · exact collide t' t h heq.symm

end SymPlGH.Decision.Arithmetic
