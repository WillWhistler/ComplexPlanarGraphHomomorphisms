module

public import SymPlGH.Problem.NativeRight.NativeRightCarryChart
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The square classes of the Fourier matrix `F₈`

For the Fourier matrix `F₈ = (ζ^{xy})` on `ℤ/8`, `ζ = exp(2πi/8)`, read through an embedding of the field of a
presentation into `ℂ`, the rows `y ↦ conj (C(x, y)²)` that define the fine classes of the right colours (the square
classes, the labels of the wire `D` of Section 14) are equal exactly when the colours agree modulo `4`:

* `fineClass_eq_iff`: two colours have the same class exactly when they agree modulo `4`;
* `classNum`: the class read as a number of `ℤ/4`, a bijection (`classNum_bijective`), with
  `classNum_fieldReaderClass`: the class of `y` is `y mod 4`;
* `fieldReaderPhase_eq_one`: every phase of a class, read against its representative, is `1`;
* `classSize_eq_two`, `chart_width_eq_two`: every class has two colours, so every class chart has width `2`.

The exponents are read in `ℤ/8` through `e k = ζ^k`; `sum_e_mul`: `∑_x e(k x) = 8 [k = 0]`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.LeafF8

open SymPlGH.TwoSorted SymPlGH.Envelope FieldReaderCycle Complex

/-! ## The root of unity `ζ = exp(2πi/8)` -/

/-- `ζ = exp(2πi/8)`. -/
def zeta8 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 8)

theorem zeta8_primitive : IsPrimitiveRoot zeta8 8 := by
  have := Complex.isPrimitiveRoot_exp 8 (by norm_num)
  simpa [zeta8] using this

/-- The exponent read in `ℤ/8`: `e k = ζ^k`. -/
def e (k : ZMod 8) : ℂ := zeta8 ^ k.val

theorem zeta8_pow_mod (n : ℕ) : zeta8 ^ n = zeta8 ^ (n % 8) := by
  conv_lhs => rw [← Nat.div_add_mod n 8, pow_add, pow_mul, zeta8_primitive.pow_eq_one, one_pow, one_mul]

theorem e_natCast (n : ℕ) : e (n : ZMod 8) = zeta8 ^ n := by
  rw [e, ZMod.val_natCast, ← zeta8_pow_mod]

theorem e_add (a b : ZMod 8) : e (a + b) = e a * e b := by
  rw [e, e, e, ← pow_add, zeta8_pow_mod (a.val + b.val), ZMod.val_add]

theorem e_zero : e 0 = 1 := by simp [e]

theorem e_eq_one_iff (k : ZMod 8) : e k = 1 ↔ k = 0 := by
  rw [e, zeta8_primitive.pow_eq_one_iff_dvd]
  constructor
  · intro h
    have hk := k.val_lt
    obtain ⟨c, hc⟩ := h
    rw [← ZMod.natCast_zmod_val k, hc]
    have : c = 0 := by omega
    simp [this]
  · rintro rfl
    simp

theorem e_mul_e_neg (k : ZMod 8) : e k * e (-k) = 1 := by
  rw [← e_add, add_neg_cancel, e_zero]

theorem norm_e (k : ZMod 8) : ‖e k‖ = 1 := by
  rw [e, norm_pow, zeta8_primitive.norm'_eq_one (by norm_num), one_pow]

theorem star_e (k : ZMod 8) : star (e k) = e (-k) := by
  have h : star (e k) * e k = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_e]
    simp
  have h2 := e_mul_e_neg k
  calc star (e k) = star (e k) * (e k * e (-k)) := by rw [h2, mul_one]
    _ = e (-k) := by rw [← mul_assoc, h, one_mul]

/-- **The character sums**: `∑_x e(k x) = 8` if `k = 0` and `0` otherwise. -/
theorem sum_e_mul (k : ZMod 8) : ∑ x : ZMod 8, e (k * x) = if k = 0 then 8 else 0 := by
  split_ifs with hk
  · subst hk
    simp [e_zero]
  · have hw : e k ≠ 1 := fun h => hk ((e_eq_one_iff k).mp h)
    have hpow : ∀ x : ZMod 8, e (k * x) = e k ^ x.val := by
      intro x
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      induction x.val with
      | zero => simp [e_zero]
      | succ n ih => rw [Nat.cast_succ, mul_add, mul_one, e_add, ih, pow_succ]
    have h8 : e k ^ 8 = 1 := by
      rw [e, ← pow_mul, mul_comm, pow_mul, zeta8_primitive.pow_eq_one, one_pow]
    have reindex : ∑ x : ZMod 8, e k ^ x.val = ∑ n ∈ Finset.range 8, e k ^ n := by
      exact Fin.sum_univ_eq_sum_range (fun n => e k ^ n) 8
    simp_rw [hpow]
    rw [reindex]
    have := geom_sum_mul (e k) 8
    rw [h8, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hw)

theorem e_injective : Function.Injective e := by
  intro a b h
  have : e (a - b) = 1 := by
    have h2 : e (a - b) * e b = e b := by rw [← e_add, sub_add_cancel, h]
    have hb : e b ≠ 0 := fun z => by simpa [z] using norm_e b
    exact (mul_eq_right₀ hb).mp h2
  exact sub_eq_zero.mp ((e_eq_one_iff _).mp this)

/-! ## The fine classes of the right colours -/

section Classes

variable {P : Presentation 8 8} (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
  (compatible : ∀ z, embed (conj z) = star (embed z))
  (fourier : ∀ x y : Fin 8, embed (P.block x y) = e (x.val * y.val))

/-- The rows of the fine classes: `y ↦ (x ↦ conj (C(x, y)²))`. -/
local notation "rows" => rightPowerConjugateRows (P := P) conj 2

include compatible fourier in
/-- **The rows read in `ℂ`**: `conj (C(x, y)²) = ζ^{-2xy}`. -/
theorem rows_read (y x : Fin 8) : embed (rows y x) = e (-(2 * (x.val * y.val))) := by
  simp only [rightPowerConjugateRows]
  rw [compatible, map_pow, fourier, sq, ← e_add, star_e, two_mul]

theorem two_mul_eq_of_mod {y y' : Fin 8} (h : y.val % 4 = y'.val % 4) :
    (2 : ZMod 8) * (y.val : ZMod 8) = 2 * (y'.val : ZMod 8) := by
  revert h; revert y y'; decide

theorem mod_of_two_mul_eq {y y' : Fin 8} (h : (2 : ZMod 8) * (y.val : ZMod 8) = 2 * (y'.val : ZMod 8)) :
    y.val % 4 = y'.val % 4 := by
  revert h; revert y y'; decide

include compatible fourier in
/-- Colours that agree modulo `4` have the same row. -/
theorem rows_eq_of_mod {y y' : Fin 8} (h : y.val % 4 = y'.val % 4) : rows y = rows y' := by
  funext x
  apply embed.injective
  rw [rows_read embed conj compatible fourier, rows_read embed conj compatible fourier]
  congr 2
  have := two_mul_eq_of_mod h
  calc (2 : ZMod 8) * (x.val * y.val) = x.val * (2 * y.val) := by ring
    _ = x.val * (2 * y'.val) := by rw [this]
    _ = 2 * (x.val * y'.val) := by ring

include fourier in
theorem block_zero_left (y : Fin 8) : P.block 0 y = 1 := by
  apply embed.injective
  rw [fourier, map_one]
  simp [e_zero]

include compatible fourier in
/-- **The square classes**: two right colours have the same fine class exactly when they agree modulo `4`. -/
theorem fineClass_eq_iff (y y' : Fin 8) :
    fieldReaderClass rows y = fieldReaderClass rows y' ↔ y.val % 4 = y'.val % 4 := by
  constructor
  · intro h
    have h' : projectiveRay P.field.K (rows y) = projectiveRay P.field.K (rows y') := congrArg Subtype.val h
    obtain ⟨c, hc⟩ := (projectiveRay_eq_iff P.field.K _ _).mp h'
    have r0 : ∀ z : Fin 8, rows z 0 = 1 := fun z => by
      simp only [rightPowerConjugateRows]
      rw [block_zero_left embed fourier, one_pow, map_one]
    have hc0 := congrFun hc 0
    simp only [Pi.smul_apply, r0, Units.smul_def, smul_eq_mul, mul_one] at hc0
    have hc1 := congrFun hc 1
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, hc0, one_mul] at hc1
    have := congrArg embed hc1
    rw [rows_read embed conj compatible fourier, rows_read embed conj compatible fourier] at this
    have := e_injective this
    apply mod_of_two_mul_eq
    simpa using this
  · intro h
    exact Subtype.ext (congrArg (projectiveRay P.field.K) (rows_eq_of_mod embed conj compatible fourier h))

/-- **The number of a square class** in `ℤ/4`: its representative modulo `4`. -/
def classNum (c : FieldReaderClass rows) : ZMod 4 := ((fieldReaderRepresentative rows c).val : ZMod 4)

theorem natCast_mod_four (n : ℕ) : ((n % 4 : ℕ) : ZMod 4) = (n : ZMod 4) := by
  simp [ZMod.natCast_mod]

include compatible fourier in
/-- **The class of `y` is `y mod 4`.** -/
theorem classNum_fieldReaderClass (y : Fin 8) : classNum conj (fieldReaderClass rows y) = (y.val : ZMod 4) := by
  have h := (fineClass_eq_iff embed conj compatible fourier _ _).mp
    (fieldReaderClass_representative rows (fieldReaderClass rows y))
  unfold classNum
  rw [← natCast_mod_four, h, natCast_mod_four]

include compatible fourier in
theorem classNum_injective : Function.Injective (classNum (P := P) conj) := by
  intro c c' h
  rw [← fieldReaderClass_representative rows c, ← fieldReaderClass_representative rows c']
  apply (fineClass_eq_iff embed conj compatible fourier _ _).mpr
  unfold classNum at h
  have := (ZMod.natCast_eq_natCast_iff' _ _ 4).mp h
  exact this

include compatible fourier in
/-- **The square classes are numbered by `ℤ/4`.** -/
theorem classNum_bijective : Function.Bijective (classNum (P := P) conj) := by
  refine ⟨classNum_injective embed conj compatible fourier, fun k => ?_⟩
  refine ⟨fieldReaderClass rows ⟨k.val, by have := k.val_lt; omega⟩, ?_⟩
  rw [classNum_fieldReaderClass embed conj compatible fourier]
  simp

include compatible fourier in
/-- The class of `y` and of `y'` agree exactly when their numbers do. -/
theorem fieldReaderClass_eq_iff_classNum (y : Fin 8) (c : FieldReaderClass rows) :
    fieldReaderClass rows y = c ↔ (y.val : ZMod 4) = classNum conj c := by
  constructor
  · rintro rfl; exact (classNum_fieldReaderClass embed conj compatible fourier y).symm
  · intro h
    apply classNum_injective embed conj compatible fourier
    rw [classNum_fieldReaderClass embed conj compatible fourier, h]

include compatible fourier in
/-- **Every phase of a class is `1`**: the row of a colour is the row of the representative of its class. -/
theorem fieldReaderPhase_eq_one (y : Fin 8) : fieldReaderPhase conj rows 8 y = 1 := by
  have : CharZero P.field.K := Algebra.charZero_of_charZero ℚ P.field.K
  have same : rows (fieldReaderRepresentative rows (fieldReaderClass rows y)) = rows y :=
    rows_eq_of_mod embed conj compatible fourier ((fineClass_eq_iff embed conj compatible fourier _ _).mp
      (fieldReaderClass_representative rows _))
  unfold fieldReaderPhase
  have regram : fieldReaderGram conj rows y (fieldReaderRepresentative rows (fieldReaderClass rows y)) =
      fieldReaderGram conj rows y y := by
    unfold fieldReaderGram; rw [same]
  rw [regram]
  have gram : fieldReaderGram conj rows y y = 8 := by
    apply embed.injective
    rw [fieldReaderGram_embed embed conj compatible, map_ofNat]
    have : ∀ x : Fin 8, embed (rows y x) * star (embed (rows y x)) = 1 := fun x => by
      rw [rows_read embed conj compatible fourier, star_e, e_mul_e_neg]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num
  rw [gram]
  exact div_self (by norm_num)

include compatible fourier in
/-- **Every square class has two colours.** -/
theorem classSize_eq_two (y : Fin 8) : fieldReaderClassSize rows y = 2 := by
  unfold fieldReaderClassSize
  rw [Finset.filter_congr (fun z _ => fineClass_eq_iff embed conj compatible fourier z y)]
  revert y; decide

include compatible fourier in
/-- **Every chart of the square classes has width `2`.** -/
theorem chart_width_eq_two (chart : FieldReaderClassChart conj rows 8) : chart.width = 2 := by
  rw [← chart.size 0, classSize_eq_two embed conj compatible fourier]

end Classes

end SymPlGH.Paper.LeafF8
