module

public import SymPlGH.Problem.ScaledRecordFamily
public import SymPlGH.FiniteType.Rays

/-!
# Ratios of nonzero values in a closed record family

Lemma 12.1, table lemma: the nonzero values of a member differ by roots of unity. Finitely many
rays at the square arity `d · d` suffice: the member reindexed along the pair of two tuples lives at
arity `d · d`, two of its positive powers lie on one ray, and the minors at the two tuples give the
root of unity (`ratio_pow_eq_one`, also for the scaled family). A member with nonnegative real values
in `ℂ` therefore has one nonzero value (`eq_of_nonneg`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Problem.CaiChen SymPlGH.Core PlanarCounting.Statement SymPlGH.Statement SymPlGH.FiniteType
open scoped ComplexOrder

variable {d : ℕ} {P : Presentation d} (family : ClosedRecordFamily P)

/-- A closed record family contains all positive powers of its functions. -/
theorem pow_mem {n : ℕ} {f : (Fin n → Fin d) → P.K} (hf : f ∈ family.functions n) :
    ∀ k : ℕ, (fun a => f a ^ (k + 1)) ∈ family.functions n
  | 0 => by simpa using hf
  | k + 1 => by
    have := family.mul (pow_mem hf k) hf
    simpa [pow_succ] using this

/-- **The nonzero values of a member differ by roots of unity.** -/
theorem ratio_pow_eq_one (finite : (projectiveRay P.K '' family.functions (d * d)).Finite)
    {n : ℕ} {f : (Fin n → Fin d) → P.K} (hf : f ∈ family.functions n) {a b : Fin n → Fin d}
    (ha : f a ≠ 0) (hb : f b ≠ 0) : ∃ k : ℕ, 0 < k ∧ (f a / f b) ^ k = 1 := by
  classical
  let index : Fin n → Fin (d * d) := fun i => finProdFinEquiv (a i, b i)
  let first : Fin (d * d) → Fin d := fun j => (finProdFinEquiv.symm j).1
  let second : Fin (d * d) → Fin d := fun j => (finProdFinEquiv.symm j).2
  let g : (Fin (d * d) → Fin d) → P.K := fun x => f (x ∘ index)
  have hg : g ∈ family.functions (d * d) := family.reindex hf index
  have g1 : g first = f a := by
    simp only [g]; congr 1; funext i
    show (finProdFinEquiv.symm (finProdFinEquiv (a i, b i))).1 = a i
    rw [Equiv.symm_apply_apply]
  have g2 : g second = f b := by
    simp only [g]; congr 1; funext i
    show (finProdFinEquiv.symm (finProdFinEquiv (a i, b i))).2 = b i
    rw [Equiv.symm_apply_apply]
  have : Finite (projectiveRay P.K '' family.functions (d * d)) := finite.to_subtype
  let ray : ℕ → (projectiveRay P.K '' family.functions (d * d)) := fun k =>
    ⟨projectiveRay P.K (fun x => g x ^ (k + 1)), ⟨_, pow_mem family hg k, rfl⟩⟩
  obtain ⟨k, l, hkl, heq⟩ := Finite.exists_ne_map_eq_of_infinite ray
  have hray : projectiveRay P.K (fun x => g x ^ (k + 1)) = projectiveRay P.K (fun x => g x ^ (l + 1)) :=
    congrArg Subtype.val heq
  have minor := ((projectiveRay_eq_iff_minors _ _).mp hray).2 first second
  simp only [g1, g2] at minor
  have hr : f a / f b ≠ 0 := div_ne_zero ha hb
  -- (fa)^(k+1) (fb)^(l+1) = (fb)^(k+1) (fa)^(l+1)
  rcases Nat.lt_or_gt_of_ne hkl with h | h
  · refine ⟨l - k, by omega, ?_⟩
    have e : (f a / f b) ^ (l - k) * ((f a) ^ (k + 1) * (f b) ^ (l + 1)) =
        (f a) ^ (l + 1) * (f b) ^ (k + 1) := by
      rw [div_pow, show l + 1 = (l - k) + (k + 1) by omega, pow_add, pow_add]
      field_simp
      ring
    have hne : (f a) ^ (k + 1) * (f b) ^ (l + 1) ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)
    have h2 : (f a) ^ (l + 1) * (f b) ^ (k + 1) = (f a) ^ (k + 1) * (f b) ^ (l + 1) := by rw [minor]; ring
    exact (mul_eq_right₀ hne).mp (e.trans h2)
  · refine ⟨k - l, by omega, ?_⟩
    have e : (f a / f b) ^ (k - l) * ((f a) ^ (l + 1) * (f b) ^ (k + 1)) =
        (f a) ^ (k + 1) * (f b) ^ (l + 1) := by
      rw [div_pow, show k + 1 = (k - l) + (l + 1) by omega, pow_add, pow_add]
      field_simp
      ring
    have hne : (f a) ^ (l + 1) * (f b) ^ (k + 1) ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)
    have h2 : (f a) ^ (k + 1) * (f b) ^ (l + 1) = (f a) ^ (l + 1) * (f b) ^ (k + 1) := by rw [minor]; ring
    exact (mul_eq_right₀ hne).mp (e.trans h2)

/-- The same for the scaled family. -/
theorem ratio_pow_eq_one_scaled (finite : (projectiveRay P.K '' family.functions (d * d)).Finite)
    {n : ℕ} {f : (Fin n → Fin d) → P.K} (hf : f ∈ family.scaled.functions n) {a b : Fin n → Fin d}
    (ha : f a ≠ 0) (hb : f b ≠ 0) : ∃ k : ℕ, 0 < k ∧ (f a / f b) ^ k = 1 := by
  obtain ⟨z, hz, g, hg, rfl⟩ := hf
  simp only [Pi.smul_apply, smul_eq_mul] at ha hb ⊢
  have ha' : g a ≠ 0 := right_ne_zero_of_mul ha
  have hb' : g b ≠ 0 := right_ne_zero_of_mul hb
  obtain ⟨k, hk, e⟩ := ratio_pow_eq_one family finite hg ha' hb'
  refine ⟨k, hk, ?_⟩
  rw [mul_div_mul_left _ _ hz]
  exact e

/-- **A member with nonnegative values in `ℂ` has one nonzero value.** -/
theorem eq_of_nonneg (finite : (projectiveRay P.K '' family.functions (d * d)).Finite)
    (ι : P.K →+* ℂ) {n : ℕ} {f : (Fin n → Fin d) → P.K} (hf : f ∈ family.scaled.functions n)
    (hnn : ∀ a, 0 ≤ ι (f a)) {a b : Fin n → Fin d} (ha : f a ≠ 0) (hb : f b ≠ 0) : f a = f b := by
  obtain ⟨k, hk, e⟩ := ratio_pow_eq_one_scaled family finite hf ha hb
  have hι : Function.Injective ι := ι.injective
  have ha' : ι (f a) ≠ 0 := by rw [Ne, ← map_zero ι]; exact fun h => ha (hι h)
  have hb' : ι (f b) ≠ 0 := by rw [Ne, ← map_zero ι]; exact fun h => hb (hι h)
  -- the ratio is a positive real with a power equal to one
  obtain ⟨x, hx0, hx⟩ : ∃ x : ℝ, 0 < x ∧ ι (f a) = x := by
    have h := hnn a
    refine ⟨(ι (f a)).re, ?_, ?_⟩
    · have := (Complex.nonneg_iff.mp h)
      rcases lt_or_eq_of_le this.1 with h1 | h1
      · exact h1
      · exfalso; apply ha'; apply Complex.ext <;> simp [← h1, this.2.symm]
    · apply Complex.ext <;> simp [(Complex.nonneg_iff.mp h).2.symm]
  obtain ⟨y, hy0, hy⟩ : ∃ y : ℝ, 0 < y ∧ ι (f b) = y := by
    have h := hnn b
    refine ⟨(ι (f b)).re, ?_, ?_⟩
    · have := (Complex.nonneg_iff.mp h)
      rcases lt_or_eq_of_le this.1 with h1 | h1
      · exact h1
      · exfalso; apply hb'; apply Complex.ext <;> simp [← h1, this.2.symm]
    · apply Complex.ext <;> simp [(Complex.nonneg_iff.mp h).2.symm]
  have e' : ((x / y : ℝ) : ℂ) ^ k = 1 := by
    have := congrArg ι e
    rw [map_pow, map_div₀, hx, hy, map_one] at this
    exact_mod_cast this
  have e'' : (x / y) ^ k = 1 := by exact_mod_cast e'
  have hxy : x / y = 1 := by
    have hpos : 0 < x / y := div_pos hx0 hy0
    exact (pow_eq_one_iff_of_nonneg hpos.le (by omega)).mp e''
  have : x = y := by
    rw [div_eq_one_iff_eq hy0.ne'] at hxy; exact hxy
  apply hι
  rw [hx, hy, this]

end SymPlGH.Evaluation.Ordinary.TypedRecord
