module

public import SymPlGH.Core.Checkerboard.CheckerboardReturnCurrentOpposite

/-!
# Column Gram of the checkerboard current chart

Orthogonal code atoms contribute to disjoint current
indices. Their constant physical diagonals normalize the
right chart on each colour.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Matrix

variable {C M : Type*} [Fintype C] [DecidableEq C] [DecidableEq M]

/-- On the right chart a fixed physical colour reads the
corresponding column of every current matrix. -/
theorem checkerboardCurrentRightChart_isometry_of_columnGram
    {scale : ℂ} (live : scale ≠ 0) (J : Matrix (C × C) M ℂ)
    (gram : ∀ b g h, (∑ a, star (J (a,b) g) * J (a,b) h) =
      if g = h then (star scale * scale)⁻¹ else 0) :
    let R := checkerboardCurrentRightChart scale J
    Rᴴ * R = 1 := by
  let R := checkerboardCurrentRightChart scale J
  ext ⟨g,b⟩ ⟨h,c⟩
  change (∑ x : C × C, star (R x (g,b)) * R x (h,c)) = (1 : Matrix (M × C) (M × C) ℂ) (g,b) (h,c)
  have term (a e : C) :
      star (R (a,e) (g,b)) * R (a,e) (h,c) =
        if e = b then if b = c then
          (star scale * scale) * (star (J (a,b) g) * J (a,b) h)
        else 0 else 0 := by
    simp only [R, checkerboardCurrentRightChart, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    by_cases first : e = b
    · subst e
      by_cases second : b = c
      · subst c
        simp only [ite_true, star_mul]
        ring
      · simp only [ite_true, ite_eq_right second, ite_eq_right (Ne.symm second), mul_zero]
    · simp only [ite_eq_right first, ite_eq_right (Ne.symm first), mul_zero, star_zero, zero_mul]
  rw [Fintype.sum_prod_type]
  simp only [term, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases colours : b = c
  · subst c
    simp only [ite_true]
    rw [← Finset.mul_sum, gram]
    by_cases atoms : g = h
    · subst h
      simp only [ite_true, Matrix.one_apply_eq, mul_inv_cancel₀ (mul_ne_zero (star_ne_zero.mpr live) live)]
    · have distinct : (g,b) ≠ (h,b) := fun e => atoms (congrArg (Prod.fst : M × C → M) e)
      simp only [ite_eq_right atoms, mul_zero, Matrix.one_apply_ne distinct]
  · have distinct : (g,b) ≠ (h,c) := fun e => colours (congrArg (Prod.snd : M × C → C) e)
    simp only [ite_eq_right colours, Finset.sum_const_zero, Matrix.one_apply_ne distinct]

/-- The orthogonality of transported atoms gives the exact
column Gram at their common diagonal normalization. -/
theorem checkerboardCurrentRightChart_isometry_of_atoms
    {scale : ℂ} (live : scale ≠ 0) (weight : ℂ) (W : Matrix C C ℂ)
    (iso : Wᴴ * W = 1) (P : M → Matrix C C ℂ)
    (orthogonal : ∀ g h, (P g)ᴴ * P h = if g = h then P g else 0)
    (diagonal : ∀ g b, (star weight * weight) * P g b b = (star scale * scale)⁻¹) :
    let J : Matrix (C × C) M ℂ := Matrix.of fun (a,b) g => weight * (W * P g) a b
    let R := checkerboardCurrentRightChart scale J
    Rᴴ * R = 1 := by
  let J : Matrix (C × C) M ℂ := Matrix.of fun (a,b) g => weight * (W * P g) a b
  apply checkerboardCurrentRightChart_isometry_of_columnGram live J
  intro b g h
  have entry (a : C) : star (J (a,b) g) * J (a,b) h =
      (star weight * weight) * (star ((W * P g) a b) * (W * P h) a b) := by
    change star (weight * (W * P g) a b) * (weight * (W * P h) a b) = _
    rw [star_mul]
    ring
  simp only [entry, ← Finset.mul_sum]
  change (star weight * weight) * ((W * P g)ᴴ * (W * P h)) b b = _
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ W, iso, Matrix.one_mul, orthogonal]
  split_ifs
  · exact diagonal _ _
  · simp only [Matrix.zero_apply, mul_zero]

end SymPlGH.CopyPartition
