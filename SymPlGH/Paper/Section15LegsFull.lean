module

public import SymPlGH.Paper.Section15LegsPerList

/-!
# Lemma 15.6 (legs) at the weighted matrix

* `FramedCyclicPresentation.copyLeft`, `FramedCyclicPresentation.copyRight`: the maps `e_x ↦ e_x^{⊗k}` and
  `e_y ↦ (C̃ e_y)^{⊗k}` into `k` legs `L_1`, `C̃ = C/√n` the normalised block of the weighted matrix;
* `FramedCyclicPresentation.copyLeft_isometry`, `FramedCyclicPresentation.copyRight_isometry`: both are isometries for
  every `k ≥ 1`;
* `FramedCyclicPresentation.lemma_15_6_full`: **Lemma 15.6**, (a) `legs_perList` and (b) at the leg degrees of the
  print.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.FramedCyclicPresentation

open Matrix
open scoped Matrix BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {entryPeriod : ℕ} (C : FramedCyclicPresentation D entryPeriod)

/-- **The normalised block of the weighted matrix**, read in `ℂ`: `C̃ = C/√n`. -/
def normBlock : Matrix (Fin q) (Fin q) ℂ := fun i j => C.field.complexEmbedding (C.normalized.block i j)

/-- The normalised block is unitary. -/
theorem normBlock_conjTranspose_mul : (C.normBlock)ᴴ * C.normBlock = 1 :=
  (Unitary.mem_iff.mp C.unitary).1

/-- **The map `e_x ↦ e_x^{⊗k}`** from a left leg into `k` legs `L_1`. -/
def copyLeft (k : ℕ) : Matrix (Fin k → Fin q) (Fin q) ℂ :=
  Matrix.of fun f x => if ∀ i, f i = x then 1 else 0

/-- **The map `e_y ↦ (C̃ e_y)^{⊗k}`** from a right leg into `k` legs `L_1`. -/
def copyRight (k : ℕ) : Matrix (Fin k → Fin q) (Fin q) ℂ :=
  Matrix.of fun f y => ∏ i, C.normBlock (f i) y

omit C in
/-- **`e_x ↦ e_x^{⊗k}` is an isometry** for `k ≥ 1`. -/
theorem copyLeft_isometry {k : ℕ} (hk : 1 ≤ k) : (copyLeft (q := q) k)ᴴ * copyLeft (q := q) k = (1 : Matrix (Fin q) (Fin q) ℂ) := by
  ext x x'
  simp only [copyLeft, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  have h0 : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [Finset.sum_eq_single (fun _ => x)]
  · by_cases h : x = x'
    · subst h; simp
    · have : ¬ ∀ i : Fin k, (fun _ : Fin k => x) i = x' := fun hall => h (hall ⟨0, hk⟩)
      simp [h]
  · intro f _ hf
    by_cases hx : ∀ i, f i = x
    · exact absurd (funext hx) hf
    · simp [hx]
  · simp

/-- **`e_y ↦ (C̃ e_y)^{⊗k}` is an isometry** for `k ≥ 1`: `⟨(C̃ e_y)^{⊗k}, (C̃ e_{y'})^{⊗k}⟩ = ⟨C̃ e_y, C̃ e_{y'}⟩^k`. -/
theorem copyRight_isometry {k : ℕ} (hk : 1 ≤ k) : (C.copyRight k)ᴴ * C.copyRight k = (1 : Matrix (Fin q) (Fin q) ℂ) := by
  ext y y'
  have hU := congrFun (congrFun C.normBlock_conjTranspose_mul y) y'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hU
  simp only [copyRight, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]
  have e : ∑ f : Fin k → Fin q, (∏ i, star (C.normBlock (f i) y)) * ∏ i, C.normBlock (f i) y' =
      ∏ _i : Fin k, ∑ a, star (C.normBlock a y) * C.normBlock a y' := by
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun f _ => (Finset.prod_mul_distrib).symm
  rw [e, hU, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  by_cases h : y = y'
  · subst h; simp
  · rw [Matrix.one_apply_ne h, zero_pow (Nat.one_le_iff_ne_zero.mp hk)]

/-- **Lemma 15.6 (legs)**, as printed. (a) For every word of sides and every list of degrees modulo the period, the
values of the gadgets with such terminals lie on finitely many lines if and only if the values built on such legs do,
and each of the two problems, that of the instances and that of the closed diagrams, is computed from the other
(`legs_perList`). (b) For a leg of degree `u` and `k ≥ 1` with `k ≡ u` for a left leg, the map `e_x ↦ e_x^{⊗k}`, and
with `k ≡ -u` for a right leg, the map `e_y ↦ (C̃ e_y)^{⊗k}`, `C̃ = C/√n` the normalised weighted matrix, is an isometry
into `k` legs `L_1`. No hypothesis of finite type is used. -/
theorem lemma_15_6_full :
    type_of% C.legs_perList ∧
    (∀ (u : Fin C.tagPeriod) (k : ℕ), 1 ≤ k → k % C.tagPeriod = u.val →
      (copyLeft (q := q) k)ᴴ * copyLeft (q := q) k = (1 : Matrix (Fin q) (Fin q) ℂ)) ∧
    (∀ (u : Fin C.tagPeriod) (k : ℕ), 1 ≤ k → (k + u.val) % C.tagPeriod = 0 →
      (C.copyRight k)ᴴ * C.copyRight k = (1 : Matrix (Fin q) (Fin q) ℂ)) :=
  ⟨C.legs_perList, fun _ _ hk _ => copyLeft_isometry hk, fun _ _ hk _ => C.copyRight_isometry hk⟩

end SymPlGH.TwoSorted.FramedCyclicPresentation
