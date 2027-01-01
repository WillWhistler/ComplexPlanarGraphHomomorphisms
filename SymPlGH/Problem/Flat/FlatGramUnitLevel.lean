module

public import SymPlGH.Problem.NeutralLevelProjector
public import PlanarHom.ProductCompatibility

/-!
# The one-level relation of a flat row Gram

The normalized squared Gram has all entries between zero and
one. Its entries equal to one are precisely the proportional
rows. The corresponding mask respects fixed-length product
collisions in any exact field that realizes this interval.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Matrix

variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]

/-- Proportionality of two rows by a nonzero complex multiplier. -/
def FlatRowsProportional (A : Matrix X Y ℂ) (i j : X) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∀ a, A i a = c * A j a

omit [Fintype X] [Nonempty Y] in
private theorem flatGram_norm_le_card (A : Matrix X Y ℂ)
    (flat : ∀ i a, ‖A i a‖ = 1) (i j : X) :
    ‖(A * Aᴴ) i j‖ ≤ (Fintype.card Y : ℝ) := by
  change ‖∑ a : Y, A i a * star (A j a)‖ ≤ _
  calc
    _ ≤ ∑ a : Y, ‖A i a * star (A j a)‖ := norm_sum_le _ _
    _ = _ := by simp [flat]

omit [Fintype X] in
/-- The normalized squared row Gram entries are at most one. -/
theorem normalizedSquaredRowGram_le_one (A : Matrix X Y ℂ)
    (flat : ∀ i a, ‖A i a‖ = 1) (i j : X) :
    normalizedSquaredRowGram A i j ≤ 1 := by
  have positive : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos (α := Y)
  unfold normalizedSquaredRowGram
  apply (div_le_iff₀ (pow_pos positive 2)).mpr
  simp only [one_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (flatGram_norm_le_card A flat i j) _

omit [Fintype X] in
/-- A normalized squared row Gram entry is one exactly when the rows are proportional. -/
theorem normalizedSquaredRowGram_eq_one_iff_flatRowsProportional
    (A : Matrix X Y ℂ) (flat : ∀ i a, ‖A i a‖ = 1) (i j : X) :
    normalizedSquaredRowGram A i j = 1 ↔ FlatRowsProportional A i j := by
  have positive : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos (α := Y)
  constructor
  · intro one
    have squared : ‖(A * Aᴴ) i j‖ ^ 2 = (Fintype.card Y : ℝ) ^ 2 := by
      have h := (div_eq_iff (pow_ne_zero 2 positive.ne')).mp one
      simpa only [one_mul] using h
    have maximal : ‖(A * Aᴴ) i j‖ = Fintype.card Y :=
      (mul_self_inj_of_nonneg (norm_nonneg _) positive.le).mp (by simpa only [pow_two] using squared)
    apply SymPlGH.complexCoordinateRows_proportional_of_maximalGram (A j) (A i)
      (Fintype.card Y : ℝ) positive
    · simp [flat]
    · simp [flat]
    · change ‖(∑ a : Y, star (A j a) * A i a)‖ = _
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] using maximal
  · rintro ⟨c, _, proportional⟩
    let a₀ : Y := Classical.choice inferInstance
    have unit : ‖c‖ = 1 := by
      have h := congrArg norm (proportional a₀)
      simpa only [norm_mul, flat, mul_one] using h.symm
    have factor : (A * Aᴴ) i j = c * (A * Aᴴ) j j := by
      change (∑ a : Y, A i a * star (A j a)) = c * ∑ a : Y, A j a * star (A j a)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun a _ => by rw [proportional a, mul_assoc])
    have eq : normalizedSquaredRowGram A i j = normalizedSquaredRowGram A j j := by
      change ‖(A * Aᴴ) i j‖ ^ 2 / (Fintype.card Y : ℝ) ^ 2 =
        ‖(A * Aᴴ) j j‖ ^ 2 / (Fintype.card Y : ℝ) ^ 2
      rw [factor, norm_mul, unit, one_mul]
    exact eq.trans (normalizedSquaredRowGram_diagonal A flat j)

variable {I K : Type} [Field K]

/-- Retain the one-level and replace every other entry by zero. -/
def unitValueMask (v : K) : K := by
  classical
  exact if v = 1 then 1 else 0

/-- The unit value mask of `0` is `0`. -/
@[simp] theorem unitValueMask_zero : unitValueMask (0 : K) = 0 := by
  simp [unitValueMask]

private theorem listProduct_interval (x : I → ℝ)
    (range : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (xs : List I) :
    0 ≤ (xs.map x).prod ∧ (xs.map x).prod ≤ 1 := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact ⟨mul_nonneg (range i).1 ih.1,
      (mul_le_of_le_one_right (range i).1 ih.2).trans (range i).2⟩

private theorem product_embedding (embed : K →+* ℂ) (a : I → K) (x : I → ℝ)
    (lift : ∀ i, embed (a i) = (x i : ℂ)) (xs : List I) :
    embed (xs.map a).prod = ((xs.map x).prod : ℂ) := by
  induction xs with
  | nil => simp
  | cons i xs ih => simp only [List.map_cons, List.prod_cons, map_mul, lift, ih, Complex.ofReal_mul]

private theorem mask_listProduct
    (embed : K →+* ℂ) (a : I → K) (x : I → ℝ)
    (lift : ∀ i, embed (a i) = (x i : ℂ))
    (range : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (xs : List I) :
    (xs.map (unitValueMask ∘ a)).prod = unitValueMask (xs.map a).prod := by
  classical
  induction xs with
  | nil => simp [unitValueMask]
  | cons i xs ih =>
    simp only [List.map_cons, List.prod_cons, Function.comp_apply, ih]
    have iff : a i * (xs.map a).prod = 1 ↔ a i = 1 ∧ (xs.map a).prod = 1 := by
      constructor
      · intro product
        have p := congrArg embed product
        rw [map_mul, product_embedding embed a x lift xs, lift, map_one,
          ← Complex.ofReal_mul, ← Complex.ofReal_one] at p
        have value := Complex.ofReal_inj.mp p
        have hxs := listProduct_interval x range xs
        have hi : x i = 1 := le_antisymm (range i).2
          (value ▸ mul_le_of_le_one_right (range i).1 hxs.2)
        have ht : (xs.map x).prod = 1 := by rw [hi, one_mul] at value; exact value
        constructor
        · apply embed.injective
          simp [lift i, hi]
        · apply embed.injective
          simp [product_embedding embed a x lift xs, ht]
      · rintro ⟨p, r⟩
        rw [p, r, one_mul]
    simp only [unitValueMask, iff]
    by_cases ha : a i = 1 <;> by_cases hb : (xs.map a).prod = 1 <;> simp [ha, hb]

/-- The one-level mask is payable by exact finite-product interpolation
for a table embedded in the real interval from zero to one. -/
theorem unitValueMask_hasProductMaps
    (embed : K →+* ℂ) (a : I → K)
    (range : ∀ i, ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ embed (a i) = (r : ℂ)) :
    PlanarHom.ProductCompatibility.HasProductMaps a (unitValueMask ∘ a) := by
  choose x nonnegative bounded lift using range
  apply PlanarHom.ProductCompatibility.hasProductMaps_of_compatible
  intro xs ys _ _ _ eq
  rw [mask_listProduct embed a x lift (fun i => ⟨nonnegative i, bounded i⟩),
    mask_listProduct embed a x lift (fun i => ⟨nonnegative i, bounded i⟩), eq]

end SymPlGH.TwoSorted
