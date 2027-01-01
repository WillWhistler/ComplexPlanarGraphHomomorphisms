module

public import SymPlGH.Paper.OrderEightFamily.Reject
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Torsion of functions with values in the Gaussian integers

Two nonzero Gaussian integers whose quotient is a root of unity differ by a unit, one of
`±1, ±i`; so torsion of a function with values in `ℤ[i]` is a finite condition, `GaussTorsion`,
and it is unchanged by multiplying the values by units.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily

/-- `u` is `v` times one of `1, -1, i, -i`. -/
def IsAssoc (u v : GaussianInt) : Prop :=
  u = v ∨ u = -v ∨ u = ⟨-v.im, v.re⟩ ∨ u = ⟨v.im, -v.re⟩

instance (u v : GaussianInt) : Decidable (IsAssoc u v) := by unfold IsAssoc; infer_instance

theorem rot_eq (v : GaussianInt) : (⟨-v.im, v.re⟩ : GaussianInt) = ⟨0, 1⟩ * v := by
  ext <;> simp

theorem rot3_eq (v : GaussianInt) : (⟨v.im, -v.re⟩ : GaussianInt) = ⟨0, -1⟩ * v := by
  ext <;> simp

theorem isAssoc_iff_mul (u v : GaussianInt) :
    IsAssoc u v ↔ u = v ∨ u = -v ∨ u = ⟨0, 1⟩ * v ∨ u = ⟨0, -1⟩ * v := by
  rw [IsAssoc, rot_eq, rot3_eq]

theorem isUnit_gauss_cases {e : GaussianInt} (he : IsUnit e) :
    e = 1 ∨ e = -1 ∨ e = ⟨0, 1⟩ ∨ e = ⟨0, -1⟩ := by
  have hn := (Zsqrtd.norm_eq_one_iff' (by norm_num) e).mpr he
  obtain ⟨a, b⟩ := e
  simp only [Zsqrtd.norm_def] at hn
  have hn' : a * a + b * b = 1 := by linarith
  have ha : a * a ≤ 1 := by nlinarith [mul_self_nonneg b]
  have hb : b * b ≤ 1 := by nlinarith [mul_self_nonneg a]
  have ha' : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith
  have hb' : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith
  obtain ⟨ha1, ha2⟩ := ha'
  obtain ⟨hb1, hb2⟩ := hb'
  interval_cases a <;> interval_cases b <;> simp_all <;> decide

/-- If the quotient of two nonzero Gaussian integers is a root of unity, they differ by a unit. -/
theorem isAssoc_of_isOfFinOrder {u v : GaussianInt} (hv : v ≠ 0)
    (h : IsOfFinOrder ((u : ℂ) / (v : ℂ))) : IsAssoc u v := by
  rw [isAssoc_iff_mul]
  obtain ⟨n, hn, hpow⟩ := h.exists_pow_eq_one
  have hv' : (v : ℂ) ≠ 0 := by rwa [Ne, GaussianInt.toComplex_eq_zero]
  have hpow' : u ^ n = v ^ n := by
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hv')] at hpow
    exact_mod_cast GaussianInt.toComplex_injective (by simpa using hpow)
  have h1 : u ∣ v := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hn.ne').mp (hpow' ▸ dvd_refl _)
  have h2 : v ∣ u := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hn.ne').mp (hpow' ▸ dvd_refl _)
  obtain ⟨e, he⟩ := h2
  have hunit : IsUnit e := by
    obtain ⟨f, hf⟩ := h1
    have : v * 1 = v * (e * f) := by rw [mul_one, ← mul_assoc, ← he, ← hf]
    exact IsUnit.of_mul_eq_one f (mul_left_cancel₀ hv this).symm
  rcases isUnit_gauss_cases hunit with rfl | rfl | rfl | rfl
  · left; simpa using he
  · right; left; simpa using he
  · right; right; left; rw [he, mul_comm]
  · right; right; right; rw [he, mul_comm]

/-- Torsion of a function with values in `ℤ[i]`: any two nonzero values differ by a unit. -/
def GaussTorsion {ι : Type} (f : ι → GaussianInt) : Prop :=
  ∀ i j, f i ≠ 0 → f j ≠ 0 → IsAssoc (f i) (f j)

instance {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → GaussianInt) :
    Decidable (GaussTorsion f) := by unfold GaussTorsion; infer_instance

theorem gaussTorsion_of_hasTorsionRatios {ι : Type} {f : ι → GaussianInt}
    (h : SymPlGH.HasTorsionRatios (fun i => (f i : ℂ))) : GaussTorsion f := by
  intro i j hi hj
  refine isAssoc_of_isOfFinOrder hj (h i j ?_ ?_) <;>
    simpa [Ne, GaussianInt.toComplex_eq_zero]

/-- Units of `ℤ[i]`. -/
def IsGaussUnit (e : GaussianInt) : Prop := e = 1 ∨ e = -1 ∨ e = ⟨0, 1⟩ ∨ e = ⟨0, -1⟩

instance (e : GaussianInt) : Decidable (IsGaussUnit e) := by unfold IsGaussUnit; infer_instance

theorem isAssoc_iff_exists (u v : GaussianInt) : IsAssoc u v ↔ ∃ e, IsGaussUnit e ∧ u = e * v := by
  rw [isAssoc_iff_mul]
  constructor
  · rintro (h | h | h | h)
    · exact ⟨1, Or.inl rfl, by simp [h]⟩
    · exact ⟨-1, Or.inr (Or.inl rfl), by simp [h]⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), h⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), h⟩
  · rintro ⟨e, he | he | he | he, rfl⟩ <;> subst he
    · left; simp
    · right; left; simp
    · right; right; left; rfl
    · right; right; right; rfl

theorem isGaussUnit_mul {e f : GaussianInt} (he : IsGaussUnit e) (hf : IsGaussUnit f) :
    IsGaussUnit (e * f) := by
  rcases he with rfl | rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl | rfl <;> decide

theorem isGaussUnit_inv {e : GaussianInt} (he : IsGaussUnit e) :
    ∃ f, IsGaussUnit f ∧ f * e = 1 := by
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨1, Or.inl rfl, by decide⟩
  · exact ⟨-1, Or.inr (Or.inl rfl), by decide⟩
  · exact ⟨⟨0, -1⟩, Or.inr (Or.inr (Or.inr rfl)), by decide⟩
  · exact ⟨⟨0, 1⟩, Or.inr (Or.inr (Or.inl rfl)), by decide⟩

theorem isGaussUnit_ne_zero {e : GaussianInt} (he : IsGaussUnit e) : e ≠ 0 := by
  rcases he with rfl | rfl | rfl | rfl <;> decide

/-- Torsion is unchanged by multiplying the values by units. -/
theorem gaussTorsion_unit_mul {ι : Type} {f : ι → GaussianInt} {e : ι → GaussianInt}
    (he : ∀ i, IsGaussUnit (e i)) (h : GaussTorsion (fun i => e i * f i)) : GaussTorsion f := by
  intro i j hi hj
  have hi' : e i * f i ≠ 0 := mul_ne_zero (isGaussUnit_ne_zero (he i)) hi
  have hj' : e j * f j ≠ 0 := mul_ne_zero (isGaussUnit_ne_zero (he j)) hj
  obtain ⟨u, hu, huv⟩ := (isAssoc_iff_exists _ _).mp (h i j hi' hj')
  simp only at huv
  obtain ⟨ei, hei, hei1⟩ := isGaussUnit_inv (he i)
  refine (isAssoc_iff_exists _ _).mpr ⟨ei * u * e j, isGaussUnit_mul (isGaussUnit_mul hei hu) (he j), ?_⟩
  calc f i = ei * (e i * f i) := by rw [← mul_assoc, hei1, one_mul]
    _ = ei * u * e j * f j := by rw [huv]; ring

/-! ### Sums of powers of `i`, without multiplication -/

/-- Adding `i ^ e` to a Gaussian integer. -/
def addPow (e : ZMod 4) (z : GaussianInt) : GaussianInt :=
  match e with
  | 0 => ⟨z.re + 1, z.im⟩
  | 1 => ⟨z.re, z.im + 1⟩
  | 2 => ⟨z.re - 1, z.im⟩
  | 3 => ⟨z.re, z.im - 1⟩

theorem addPow_eq (e : ZMod 4) (z : GaussianInt) : addPow e z = gpow e + z := by
  fin_cases e <;> ext <;> simp [addPow, gpow] <;> ring

/-- The sum of `i ^ e` over the exponents `e` of a list; `none` adds nothing. -/
def usumO : List (Option (ZMod 4)) → GaussianInt
  | [] => 0
  | none :: l => usumO l
  | some e :: l => addPow e (usumO l)

/-- The value of an optional exponent. -/
def optPow : Option (ZMod 4) → GaussianInt
  | none => 0
  | some e => gpow e

theorem usumO_eq : ∀ l : List (Option (ZMod 4)), usumO l = (l.map optPow).sum
  | [] => rfl
  | none :: l => by simp [usumO, usumO_eq l, optPow]
  | some e :: l => by simp [usumO, usumO_eq l, optPow, addPow_eq]

theorem usumO_ofFn {k : ℕ} (f : Fin k → Option (ZMod 4)) :
    usumO (List.ofFn f) = ∑ z, optPow (f z) := by
  rw [usumO_eq, List.map_ofFn, List.sum_ofFn]; rfl

end SymPlGH.Paper.OrderEightFamily
