module

public import SymPlGH.Paper.Section14C8Weight
public import SymPlGH.Paper.Section14LeafF8Carrier

/-!
# The square classes of `C₈` read through a presentation

Section 14, the worked instance "The matrix `C₈` on two parallel edges", the paragraph on the squares. For a
presentation whose block, read in `ℂ` through an embedding of its field, is the matrix `C₈` (in the Gaussian integers,
`ExamplesC8.c8`), the rows `y ↦ conj (C(x, y)²)` that define the fine classes of the right colours (the square
classes, the labels of the wires `D_{c₁}`, `D_{c₃}`) are equal exactly when the colours agree up to the bit `x₂`, that
is modulo `4`:

* `fineClass_eq_iff`: two colours have the same class exactly when they agree modulo `4`;
* `classNum`: the class read as a number of `ℤ/4` (the square class `{J, J + 4}` has the number `J`), a bijection
  (`classNum_bijective`), with `classNum_fieldReaderClass`: the class of `y` is `y mod 4`;
* `fieldReaderPhase_eq_one`: every phase of a class, read against its representative, is `1`;
* `classSize_eq_two`, `chart_width_eq_two`: every class has two colours, so every class chart has width `2`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.RouteC8

open SymPlGH.TwoSorted SymPlGH.Envelope FieldReaderCycle Complex SymPlGH.Paper.ExamplesC8

/-! ## Facts in the Gaussian integers -/

theorem c8_pow_four : ∀ x y : Fin 8, c8 x y ^ 4 = 1 := by
  decide +kernel

theorem star_c8 : ∀ x y : Fin 8, star (c8 x y) = c8 x y ^ 3 := by
  decide +kernel

theorem c8_pow_mod (x y : Fin 8) (n : ℕ) : c8 x y ^ n = c8 x y ^ (n % 4) := by
  conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, c8_pow_four, one_pow, one_mul]

/-- The rows of the squares are equal when the colours agree modulo `4`. -/
theorem sq_rows_of_mod : ∀ y y' : Fin 8, y.val % 4 = y'.val % 4 → ∀ x : Fin 8, c8 x y ^ 2 = c8 x y' ^ 2 := by
  decide +kernel

/-- Two rows of the squares with vanishing minors belong to colours that agree modulo `4`. -/
theorem mod_of_sq_minors : ∀ y y' : Fin 8,
    (∀ x : Fin 8, star (c8 x y ^ 2) * star (c8 0 y' ^ 2) = star (c8 0 y ^ 2) * star (c8 x y' ^ 2)) →
      y.val % 4 = y'.val % 4 := by
  decide +kernel

theorem star_toComplex (z : GaussianInt) : star (GaussianInt.toComplex z) = GaussianInt.toComplex (star z) := by
  rw [GaussianInt.toComplex_star]; rfl

theorem sq_mul_star_sq : ∀ x y : Fin 8, c8 x y ^ 2 * star (c8 x y ^ 2) = 1 := by
  decide +kernel

/-! ## The fine classes of the right colours -/

section Classes

variable {P : Presentation 8 8} (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
  (compatible : ∀ z, embed (conj z) = star (embed z))
  (hc8 : ∀ x y : Fin 8, embed (P.block x y) = GaussianInt.toComplex (c8 x y))

/-- The rows of the fine classes: `y ↦ (x ↦ conj (C(x, y)²))`. -/
local notation "rows" => rightPowerConjugateRows (P := P) conj 2

include compatible hc8 in
/-- **The rows read in `ℂ`**: `conj (C(x, y)²)`, a Gaussian integer. -/
theorem rows_read (y x : Fin 8) : embed (rows y x) = GaussianInt.toComplex (star (c8 x y ^ 2)) := by
  simp only [rightPowerConjugateRows]
  rw [compatible, map_pow, hc8, ← map_pow, GaussianInt.toComplex_star]
  rfl

include compatible hc8 in
/-- Colours that agree modulo `4` have the same row. -/
theorem rows_eq_of_mod {y y' : Fin 8} (h : y.val % 4 = y'.val % 4) : rows y = rows y' := by
  funext x
  apply embed.injective
  rw [rows_read embed conj compatible hc8, rows_read embed conj compatible hc8, sq_rows_of_mod y y' h x]

include compatible hc8 in
/-- **The square classes**: two right colours have the same fine class exactly when they agree modulo `4`. -/
theorem fineClass_eq_iff (y y' : Fin 8) :
    fieldReaderClass rows y = fieldReaderClass rows y' ↔ y.val % 4 = y'.val % 4 := by
  constructor
  · intro h
    have h' : projectiveRay P.field.K (rows y) = projectiveRay P.field.K (rows y') := congrArg Subtype.val h
    obtain ⟨c, hc⟩ := (projectiveRay_eq_iff P.field.K _ _).mp h'
    apply mod_of_sq_minors
    intro x
    have hx := congrFun hc x
    have h0 := congrFun hc 0
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul] at hx h0
    have minor : rows y x * rows y' 0 = rows y 0 * rows y' x := by
      rw [← hx, ← h0]; ring
    have := congrArg embed minor
    simp only [map_mul, rows_read embed conj compatible hc8] at this
    rw [← map_mul, ← map_mul] at this
    exact GaussianInt.toComplex_injective this
  · intro h
    exact Subtype.ext (congrArg (projectiveRay P.field.K) (rows_eq_of_mod embed conj compatible hc8 h))

/-- **The number of a square class** in `ℤ/4`: its representative modulo `4`. -/
def classNum (c : FieldReaderClass rows) : ZMod 4 := ((fieldReaderRepresentative rows c).val : ZMod 4)

include compatible hc8 in
/-- **The class of `y` is `y mod 4`.** -/
theorem classNum_fieldReaderClass (y : Fin 8) : classNum conj (fieldReaderClass rows y) = (y.val : ZMod 4) := by
  have h := (fineClass_eq_iff embed conj compatible hc8 _ _).mp
    (fieldReaderClass_representative rows (fieldReaderClass rows y))
  unfold classNum
  rw [← LeafF8.natCast_mod_four, h, LeafF8.natCast_mod_four]

include compatible hc8 in
theorem classNum_injective : Function.Injective (classNum (P := P) conj) := by
  intro c c' h
  rw [← fieldReaderClass_representative rows c, ← fieldReaderClass_representative rows c']
  apply (fineClass_eq_iff embed conj compatible hc8 _ _).mpr
  unfold classNum at h
  exact (ZMod.natCast_eq_natCast_iff' _ _ 4).mp h

include compatible hc8 in
/-- **The square classes are numbered by `ℤ/4`.** -/
theorem classNum_bijective : Function.Bijective (classNum (P := P) conj) := by
  refine ⟨classNum_injective embed conj compatible hc8, fun k => ?_⟩
  refine ⟨fieldReaderClass rows ⟨k.val, by have := k.val_lt; omega⟩, ?_⟩
  rw [classNum_fieldReaderClass embed conj compatible hc8]
  simp

include compatible hc8 in
/-- The class of `y` is `c` exactly when their numbers agree. -/
theorem fieldReaderClass_eq_iff_classNum (y : Fin 8) (c : FieldReaderClass rows) :
    fieldReaderClass rows y = c ↔ (y.val : ZMod 4) = classNum conj c := by
  constructor
  · rintro rfl; exact (classNum_fieldReaderClass embed conj compatible hc8 y).symm
  · intro h
    apply classNum_injective embed conj compatible hc8
    rw [classNum_fieldReaderClass embed conj compatible hc8, h]

include compatible hc8 in
/-- **Every phase of a class is `1`**: the row of a colour is the row of the representative of its class. -/
theorem fieldReaderPhase_eq_one (y : Fin 8) : fieldReaderPhase conj rows 8 y = 1 := by
  have : CharZero P.field.K := Algebra.charZero_of_charZero ℚ P.field.K
  have same : rows (fieldReaderRepresentative rows (fieldReaderClass rows y)) = rows y :=
    rows_eq_of_mod embed conj compatible hc8 ((fineClass_eq_iff embed conj compatible hc8 _ _).mp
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
      rw [rows_read embed conj compatible hc8, star_toComplex, ← map_mul, star_star, mul_comm,
        sq_mul_star_sq, map_one]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num
  rw [gram]
  exact div_self (by norm_num)

include compatible hc8 in
/-- **Every square class has two colours.** -/
theorem classSize_eq_two (y : Fin 8) : fieldReaderClassSize rows y = 2 := by
  unfold fieldReaderClassSize
  rw [Finset.filter_congr (fun z _ => fineClass_eq_iff embed conj compatible hc8 z y)]
  revert y; decide

include compatible hc8 in
/-- **Every chart of the square classes has width `2`.** -/
theorem chart_width_eq_two (chart : FieldReaderClassChart conj rows 8) : chart.width = 2 := by
  rw [← chart.size 0, classSize_eq_two embed conj compatible hc8]

include compatible hc8 in
/-- A sum over the square classes is a sum over `ℤ/4`. -/
theorem sum_classes [Fintype (FieldReaderClass rows)] (g : ZMod 4 → ℂ) :
    ∑ c : FieldReaderClass rows, g (classNum conj c) = ∑ m : ZMod 4, g m :=
  (classNum_bijective embed conj compatible hc8).sum_comp g

end Classes

end SymPlGH.Paper.RouteC8
