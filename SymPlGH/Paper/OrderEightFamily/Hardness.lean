module

public import SymPlGH.Paper.OrderEightFamily.GroupTypeInvariance
public import SymPlGH.Paper.OrderEightFamily.Reduction
public import SymPlGH.Paper.OrderEight.PlanarValuesAllGraphs
public import SymPlGH.Paper.AllGraphs.RootsOfUnityHardness

/-!
# The cores `E_j` are not of group type; the 32 matrices are hard on all graphs

A matrix of group type has the rows of its normalisation closed under the entrywise product
(`IsOfGroupType.rowsClosed`), since its Hadamard factor is a bicharacter. For the cores `E_j`
the square of the row of the label `100` is not a row, so they are not of group type. The 32
matrices of the family are Hadamard matrices of fourth roots of unity whose rows fail the group
condition, so their problems on all graphs are hard (Section 50.9 of the paper).
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily

open SymPlGH.Paper.OrderEight SymPlGH.Paper.QuadraticPhase SymPlGH.Paper.AllGraphs
open scoped ComplexConjugate

theorem unitBichar_ne_zero {Γ : Type} [AddCommGroup Γ] {β : Γ → Γ → ℂ} (hβ : IsUnitBichar β)
    (u v : Γ) : β u v ≠ 0 := by
  intro h; have := hβ.norm_one u v; rw [h, norm_zero] at this; exact zero_ne_one this

/-- **Group type gives the group condition**: the rows of the matrix normalised at any colour are
closed under the entrywise product. -/
theorem IsOfGroupType.rowsClosed {C : Type} [Fintype C] {N : Matrix C C ℂ} (h : IsOfGroupType N)
    (o : C) : RowsClosed N o := by
  obtain ⟨Γ, i1, i2, a, φ, M, β, c, ha, hM, hφ, hβ, hs, -, -, hN⟩ := h
  have hφ0 : ∀ y, φ y ≠ 0 := fun y h0 => by
    have := hφ y; rw [h0, zero_pow hM.ne'] at this; exact zero_ne_one this
  by_cases hc : c = 0
  · intro u v
    refine ⟨u, fun x => ?_⟩
    simp [rowNormalised, hN, hc]
  have hβ0 := unitBichar_ne_zero hβ
  have hadd_r : ∀ u v v', β u (v + v') = β u v * β u v' := hβ.add_right
  have key : ∀ x y, rowNormalised N o x y = β (a x - a o) (a y - a o) := by
    intro x y
    have e1 : β (a x) (a y) = β (a x - a o) (a y - a o) * β (a x - a o) (a o) * β (a o) (a y) := by
      rw [← hadd_r, sub_add_cancel, ← hβ.add_left, sub_add_cancel]
    have e2 : β (a x) (a o) = β (a x - a o) (a o) * β (a o) (a o) := by
      rw [← hβ.add_left, sub_add_cancel]
    simp only [rowNormalised, hN, e1, e2]
    field_simp [hφ0, hβ0, hc]
  intro u v
  obtain ⟨w, hw⟩ := ha (a u + a v - a o)
  refine ⟨w, fun y => ?_⟩
  rw [key, key, key, hw, ← hβ.add_left]
  congr 1; abel

/-- The core `E_j`. -/
noncomputable def coreE (j : ZMod 4) : Matrix (Fin 8) (Fin 8) ℂ := canonicalCore [j, 1, 2, 2, 0, 0] 8 8

theorem rowNormalised_ofExponents {n : ℕ} (E : Fin n → Fin n → ZMod 4) (o x y : Fin n) :
    rowNormalised (ofExponents E) o x y = cpow (E x y + E o o - E x o - E o y) := by
  simp only [rowNormalised, ofExponents]
  rw [div_eq_iff (mul_ne_zero (cpow_ne_zero _) (cpow_ne_zero _)), ← cpow_add, ← cpow_add,
    ← cpow_add]
  congr 1; ring

/-- **The cores `E_j` are not of group type**: the square of the row of the label `100` is not a
row. -/
theorem coreE_not_rowsClosed (j : ZMod 4) : ¬ RowsClosed (coreE j) 0 := by
  intro h
  obtain ⟨w, hw⟩ := h 1 1
  clear h
  simp only [coreE, canonicalCore, rowNormalised_ofExponents, ← cpow_add] at hw
  have hw' := fun c => cpow_injective (hw c)
  clear hw
  revert j w hw'
  decide

theorem coreE_not_isOfGroupType (j : ZMod 4) : ¬ IsOfGroupType (coreE j) :=
  fun h => coreE_not_rowsClosed j (h.rowsClosed 0)

/-! ### The 32 matrices are hard on all graphs -/

theorem cpow_pow_three (a : ZMod 4) : cpow a ^ 3 = cpow (3 * a) := by
  rw [show (3 : ZMod 4) = ((3 : ℕ) : ZMod 4) from rfl, cpow_natCast_mul]

theorem family_hadamard (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) (a b : Fin 8) :
    ∑ c, family e j k l a c * family e j k l b c ^ 3 = if a = b then (8 : ℂ) else 0 := by
  have h : ∀ a b : Fin 8, ∑ c, gpow (familyExponent e j k l a c + 3 * familyExponent e j k l b c) =
      if a = b then (8 : GaussianInt) else 0 := by
    revert e j k l; decide
  show ∑ c, cpow (familyExponent e j k l a c) * cpow (familyExponent e j k l b c) ^ 3 = _
  simp only [cpow_pow_three]
  simp only [← cpow_add]
  simp only [cpow_eq_gpow]
  rw [← map_sum, h a b]; split_ifs <;> simp only [map_zero, map_ofNat]

/-- **The 32 matrices of the family are hard on all graphs.** -/
theorem family_isAllGraphsHard (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) :
    IsAllGraphsHard (family e j k l) := by
  intro P M φ hφ
  have hinj := φ.injective
  refine fourthRootHadamard_graphMatrixHard_of_roots P M (fun a b => hinj ?_) (fun a b => hinj ?_)
    ⟨0, 2, 0, fun y lam hl => ?_⟩
  · rw [map_pow, hφ, map_one]; exact (cpow_pow_four _)
  · rw [map_sum]; simp only [map_mul, map_pow, hφ]
    rw [family_hadamard]; split_ifs <;> simp [map_ofNat]
  · have hc : ∀ c, cpow (familyExponent e j k l 0 c + 3 * familyExponent e j k l 2 c +
        familyExponent e j k l 0 c) = φ lam * cpow (familyExponent e j k l y c) := by
      intro c
      have := congrArg φ (hl c)
      simp only [map_mul, map_pow, hφ, family, ofExponents] at this
      rw [cpow_add, cpow_add, ← cpow_pow_three]
      exact this
    have hl0 : φ lam = cpow (familyExponent e j k l 0 0 + 3 * familyExponent e j k l 2 0 +
        familyExponent e j k l 0 0 - familyExponent e j k l y 0) := by
      have := hc 0
      rw [sub_eq_add_neg, cpow_add, this, mul_assoc, ← cpow_add, add_neg_cancel]; simp [cpow]
    have hall : ∀ c, familyExponent e j k l 0 c + 3 * familyExponent e j k l 2 c +
        familyExponent e j k l 0 c - familyExponent e j k l y c =
        familyExponent e j k l 0 0 + 3 * familyExponent e j k l 2 0 +
        familyExponent e j k l 0 0 - familyExponent e j k l y 0 := by
      intro c
      apply cpow_injective
      rw [← hl0, sub_eq_add_neg, cpow_add, hc c, mul_assoc, ← cpow_add, add_neg_cancel]; simp [cpow]
    have key : ∀ (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) (y : Fin 8), ¬ ∀ c : Fin 8,
        familyExponent e j k l 0 c + 3 * familyExponent e j k l 2 c +
          familyExponent e j k l 0 c - familyExponent e j k l y c =
        familyExponent e j k l 0 0 + 3 * familyExponent e j k l 2 0 +
          familyExponent e j k l 0 0 - familyExponent e j k l y 0 := by decide
    exact key e j k l y hall

end SymPlGH.Paper.OrderEightFamily
