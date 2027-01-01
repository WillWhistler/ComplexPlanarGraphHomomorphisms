module

public import SymPlGH.Paper.OrderEight.PlanarValuesGroupType

@[expose] public section

noncomputable section

/-!
# Normalised rows closed under products give the bicharacter form

For a matrix `N` with nonzero entries and a colour `o`, the normalised matrix at `o` is
`F(x, y) = N(x, y) N(o, o) / (N(x, o) N(o, y))`; its row and column at `o` consist of ones. If
`N` is symmetric, its entries are fourth roots of unity, its rows are orthogonal, and the rows of
`F` are closed under the entrywise product, then the rows of `F` form a finite abelian group `A`
under that product, `x ↦ F_x` is a bijection of the colours with `A`, and `F` is a nondegenerate
symmetric bicharacter of `A`; so `N(x, y) = N(o, o)⁻¹ N(x, o) N(y, o) F(x, y)` has the
bicharacter form on `A`. This is the step from the group condition of Cai, Chen and Lu to the
bicharacter form in the proof of Lemma 46.3(b), (c).

With the comparison of Section 50, a symmetric matrix with the values of the matrix of order
eight on plane multigraphs has, at no colour, normalised rows closed under products.
-/

namespace SymPlGH.Paper.OrderEight

open PlanarCounting.Statement SymPlGH.Paper SymPlGH.Paper.Example

/-- The matrix normalised at the colour `o`: `F(x, y) = N(x, y) N(o, o) / (N(x, o) N(o, y))`. -/
noncomputable def rowNormalised {C : Type} (N : Matrix C C ℂ) (o x y : C) : ℂ :=
  N x y * N o o / (N x o * N o y)

/-- The rows of the matrix normalised at `o` are closed under the entrywise product: the group
condition at `o`. -/
def RowsClosed {C : Type} (N : Matrix C C ℂ) (o : C) : Prop :=
  ∀ u v, ∃ w, ∀ c, rowNormalised N o u c * rowNormalised N o v c = rowNormalised N o w c

section Rows

variable {C : Type} {N : Matrix C C ℂ}

theorem ne_zero_of_pow_four (hroot : ∀ x y, N x y ^ 4 = 1) (x y : C) : N x y ≠ 0 := by
  intro h
  have := hroot x y
  rw [h, zero_pow (by norm_num)] at this
  exact zero_ne_one this

theorem rowNormalised_pow_four (hroot : ∀ x y, N x y ^ 4 = 1) (o x y : C) :
    rowNormalised N o x y ^ 4 = 1 := by
  rw [rowNormalised, div_pow, mul_pow, mul_pow, hroot, hroot, hroot, hroot]
  norm_num

theorem rowNormalised_ne_zero (hroot : ∀ x y, N x y ^ 4 = 1) (o x y : C) :
    rowNormalised N o x y ≠ 0 := by
  have h := ne_zero_of_pow_four hroot
  unfold rowNormalised
  exact div_ne_zero (mul_ne_zero (h x y) (h o o)) (mul_ne_zero (h x o) (h o y))

theorem rowNormalised_self (hroot : ∀ x y, N x y ^ 4 = 1) (o c : C) :
    rowNormalised N o o c = 1 := by
  have h := ne_zero_of_pow_four hroot
  unfold rowNormalised
  rw [mul_comm (N o c)]
  exact div_self (mul_ne_zero (h o o) (h o c))

/-- The normalised row of `x`, as a function to the units. -/
noncomputable def rowUnit (hroot : ∀ x y, N x y ^ 4 = 1) (o x : C) : C → ℂˣ :=
  fun c => Units.mk0 (rowNormalised N o x c) (rowNormalised_ne_zero hroot o x c)

/-- The group of the normalised rows, when they are closed under products. -/
def rowGroup (hroot : ∀ x y, N x y ^ 4 = 1) (o : C) (hcl : RowsClosed N o) :
    Subgroup (C → ℂˣ) where
  carrier := Set.range (rowUnit hroot o)
  mul_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := hcl u v
    exact ⟨w, funext fun c => Units.ext (by simp [rowUnit, hw c])⟩
  one_mem' := ⟨o, funext fun c => Units.ext (by simp [rowUnit, rowNormalised_self hroot])⟩
  inv_mem' := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨w₁, h₁⟩ := hcl x x
    obtain ⟨w₂, h₂⟩ := hcl x w₁
    refine ⟨w₂, funext fun c => Units.ext ?_⟩
    have h4 := rowNormalised_pow_four hroot o x c
    have hne := rowNormalised_ne_zero hroot o x c
    simp only [rowUnit, Pi.inv_apply, Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [← h₂ c, ← h₁ c]
    apply eq_inv_of_mul_eq_one_left
    linear_combination h4

/-- Orthogonal rows give distinct normalised rows. -/
theorem rowNormalised_injective [Fintype C] (hroot : ∀ x y, N x y ^ 4 = 1)
    (horth : ∀ x y, x ≠ y → ∑ c, N x c * starRingEnd ℂ (N y c) = 0) (o : C) {x y : C}
    (hxy : ∀ c, rowNormalised N o x c = rowNormalised N o y c) : x = y := by
  by_contra hne
  have h := ne_zero_of_pow_four hroot
  have hrow : ∀ c, N x c = N x o / N y o * N y c := by
    intro c
    have := hxy c
    unfold rowNormalised at this
    field_simp [h x o, h y o, h o c, h o o] at this
    field_simp [h y o]
    linear_combination this
  have hsum := horth x y hne
  rw [Finset.sum_congr rfl fun c _ => by rw [hrow c]] at hsum
  simp only [mul_assoc] at hsum
  rw [← Finset.mul_sum] at hsum
  rw [Finset.sum_congr rfl fun c _ => mul_conj_eq_one (hroot y c)] at hsum
  have hcard : (Fintype.card C : ℂ) ≠ 0 := by
    have : 0 < Fintype.card C := Fintype.card_pos_iff.mpr ⟨o⟩
    exact_mod_cast this.ne'
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
  exact hcard ((mul_eq_zero.mp hsum).resolve_left (div_ne_zero (h x o) (h y o)))

instance rowGroup_finite [Finite C] (hroot : ∀ x y, N x y ^ 4 = 1) (o : C) (hcl : RowsClosed N o) :
    Finite (rowGroup hroot o hcl) :=
  inferInstanceAs (Finite (Set.range (rowUnit hroot o)))

/-- The colours as the elements of the group of normalised rows. -/
noncomputable def rowEquiv [Fintype C] (hroot : ∀ x y, N x y ^ 4 = 1)
    (horth : ∀ x y, x ≠ y → ∑ c, N x c * starRingEnd ℂ (N y c) = 0) (o : C)
    (hcl : RowsClosed N o) : C ≃ Additive (rowGroup hroot o hcl) :=
  Equiv.ofBijective (fun x => Additive.ofMul ⟨rowUnit hroot o x, x, rfl⟩)
    ⟨fun x y hxy => by
      have h := congrArg (fun g => ((Additive.toMul g : rowGroup hroot o hcl) : C → ℂˣ)) hxy
      simp only [toMul_ofMul] at h
      exact rowNormalised_injective hroot horth o fun c => congrArg Units.val (congrFun h c),
     fun g => by
      obtain ⟨x, hx⟩ := (Additive.toMul g).2
      exact ⟨x, Additive.toMul.injective (Subtype.ext hx)⟩⟩

theorem rowEquiv_apply_val [Fintype C] (hroot : ∀ x y, N x y ^ 4 = 1)
    (horth : ∀ x y, x ≠ y → ∑ c, N x c * starRingEnd ℂ (N y c) = 0) (o : C)
    (hcl : RowsClosed N o) (x c : C) :
    ((((Additive.toMul (rowEquiv hroot horth o hcl x) : rowGroup hroot o hcl) : C → ℂˣ) c :
      ℂˣ) : ℂ) = rowNormalised N o x c := rfl

/-- **The bicharacter form from closed normalised rows.** -/
theorem hasBicharacterForm_of_rowsClosed [Fintype C] (hsymm : ∀ x y, N x y = N y x)
    (hroot : ∀ x y, N x y ^ 4 = 1)
    (horth : ∀ x y, x ≠ y → ∑ c, N x c * starRingEnd ℂ (N y c) = 0) (o : C)
    (hcl : RowsClosed N o) : HasBicharacterForm N (Additive (rowGroup hroot o hcl)) := by
  have h := ne_zero_of_pow_four hroot
  set α := rowEquiv hroot horth o hcl
  let b : Additive (rowGroup hroot o hcl) → Additive (rowGroup hroot o hcl) → ℂ := fun g g' =>
    ((((Additive.toMul g : rowGroup hroot o hcl) : C → ℂˣ) (α.symm g') : ℂˣ) : ℂ)
  have hb : ∀ x y, b (α x) (α y) = rowNormalised N o x y := by
    intro x y
    simp only [b, Equiv.symm_apply_apply]
    exact rowEquiv_apply_val hroot horth o hcl x y
  refine ⟨α, b, (N o o)⁻¹, fun x => N x o, ⟨?_, ?_, ?_, ?_⟩, inv_ne_zero (h o o),
    fun x => h x o, fun x y => ?_⟩
  · intro g g' y
    simp only [b, toMul_add, Subgroup.coe_mul, Pi.mul_apply, Units.val_mul]
  · intro g g'
    obtain ⟨x, rfl⟩ := α.surjective g
    obtain ⟨y, rfl⟩ := α.surjective g'
    rw [hb, hb]
    unfold rowNormalised
    rw [hsymm x y, hsymm o x, hsymm o y]
    ring
  · intro g g'
    exact Units.ne_zero _
  · intro g hg
    have h1 : (Additive.toMul g : rowGroup hroot o hcl) = 1 := by
      apply Subtype.ext
      funext c
      apply Units.ext
      have := hg (α c)
      simp only [b, Equiv.symm_apply_apply] at this
      exact this
    simpa using congrArg Additive.ofMul h1
  · rw [hb]
    unfold rowNormalised
    rw [hsymm o y]
    field_simp [h o o, h x o, h y o]

/-- **The group condition fails for a matrix with the values of the matrix of order eight on
plane multigraphs**: at no colour are its normalised rows closed under products. -/
theorem not_rowsClosed_of_hasPlanarValuesOf [Fintype C] [DecidableEq C] (hN : N.IsSymm)
    (h : HasPlanarValuesOf N orderEightComplex) (o : C) : ¬ RowsClosed N o := by
  intro hcl
  have hroot := pow_four_eq_one_of_hasPlanarValuesOf h
  have hhad := mul_conjTranspose_of_hasPlanarValuesOf hN h
  have horth : ∀ x y, x ≠ y → ∑ c, N x c * starRingEnd ℂ (N y c) = 0 := by
    intro x y hxy
    have := congrFun (congrFun hhad x) y
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_ne hxy, smul_zero] at this
    simpa [Matrix.conjTranspose_apply] using this
  have hsymm : ∀ x y, N x y = N y x := fun x y => (hN.apply x y).symm
  classical
  let _ : Fintype (Additive (rowGroup hroot o hcl)) :=
    Fintype.ofFinite (rowGroup hroot o hcl)
  exact not_hasPlanarValuesOf_orderEight_of_bicharacterForm
    (hasBicharacterForm_of_rowsClosed hsymm hroot horth o hcl) h

end Rows

end SymPlGH.Paper.OrderEight
