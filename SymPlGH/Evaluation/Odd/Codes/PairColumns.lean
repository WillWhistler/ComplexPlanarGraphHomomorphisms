module

public import SymPlGH.Evaluation.Odd.Codes.BundleCode

/-!
# The opened tensor product of two columns over the COPY algebra is their balanced product (Lemma 15.17)

Section 15 (the bundle product `X_ ⊗ Y_` is `U_K(X^1 ⊗_K Y^2)` by an actual unitary; the inverse
crosses the coefficient of the second factor with the first by the passage), Lemma 13.25 (the tensor rule).

Over the COPY algebra of a finite set `X` with a unitary passage `c` past the coordinates `Y` of a word, a column
`r : Y → X → ℂ` gives the map `diagCol r : X ⊗ 1 → X ⊗ Y`, `e_t ↦ Σ_y r y t (e_t ⊗ y)`. The left tensor rule of the
column of `x` through the passage, after the column of `y`, applied to the unit, is the balanced product `J̃` of the two
columns (`ltensor_diagCol_unit`): both cross the point of the second column with the coordinate of the first by the
passage and multiply the points. No naturality of the columns is needed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **The map of a column** over the COPY algebra: `e_t ↦ Σ_y r y t (e_t ⊗ y)`. -/
def diagCol (r : Y → X → ℂ) : Matrix (X × Y) (X × Unit) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then r p.2 p.1 else 0

/-- The map of a column into the coordinates of a word beside the empty word. -/
def diagCol' (r : Y → X → ℂ) : Matrix (X × (Y × Unit)) (X × Unit) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then r p.2.1 p.1 else 0

/-- The value of a column at the unit. -/
def diagColVec (r : Y → X → ℂ) : Matrix (X × Y) Unit ℂ := Matrix.of fun p _ => r p.2 p.1
/-- Reordering four sums over two pairs of indices. -/
theorem sum4_swap_pairs {A B : Type} [Fintype A] [Fintype B] (f : A → B → B → A → ℂ) :
    ∑ x, ∑ x₁, ∑ x₂, ∑ i, f x x₁ x₂ i = ∑ x₂, ∑ i, ∑ x, ∑ x₁, f x x₁ x₂ i := by
  calc ∑ x, ∑ x₁, ∑ x₂, ∑ i, f x x₁ x₂ i = ∑ x, ∑ x₂, ∑ x₁, ∑ i, f x x₁ x₂ i :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x₂, ∑ x, ∑ x₁, ∑ i, f x x₁ x₂ i := Finset.sum_comm
    _ = ∑ x₂, ∑ x, ∑ i, ∑ x₁, f x x₁ x₂ i :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x₂, ∑ i, ∑ x, ∑ x₁, f x x₁ x₂ i := Finset.sum_congr rfl fun _ _ => Finset.sum_comm


/-- **The opened tensor product of two columns at the unit is their balanced product.** -/
theorem ltensor_diagCol_unit (c : Matrix (Y × X) (X × Y) ℂ) (hc : c * cᴴ = 1) (hc' : cᴴ * c = 1)
    (rx ry : Y → X → ℂ) (t : X) (y₁ y₂ : Y) :
    (ltensorMat c (diagCol rx) * diagCol' ry * BundleCodeReads.colA X) (t, (y₁, y₂)) () =
      ∑ q, jt (copyReg X) (unitaryPass c hc hc') Y (t, (y₁, y₂)) q * (diagColVec ry q.1 () * diagColVec rx q.2 ()) := by
  have hL : (ltensorMat c (diagCol rx) * diagCol' ry * BundleCodeReads.colA X) (t, (y₁, y₂)) () =
      ∑ x', ∑ z'', ∑ z, ∑ s, star (c (z, s) (t, y₁)) * rx y₂ s * c (z, s) (x', z'') * ry z'' x' := by
    simp only [ltensorMat, passInMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, diagCol, diagCol', BundleCodeReads.colA, Matrix.of_apply, Fintype.sum_prod_type,
      Fintype.sum_unique]
    simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, apply_ite (star : ℂ → ℂ), star_zero, Finset.sum_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero]
  have hR : ∑ q, jt (copyReg X) (unitaryPass c hc hc') Y (t, (y₁, y₂)) q *
      (diagColVec ry q.1 () * diagColVec rx q.2 ()) =
      ∑ x', ∑ z'', ∑ s, ∑ z, star (c (z, s) (t, y₁)) * c (z, s) (x', z'') * (ry z'' x' * rx y₂ s) := by
    simp only [jt, passRightAct, unitaryPass, rightMulR_copyReg, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply, Pi.single_apply, diagColVec, Matrix.of_apply,
      Fintype.sum_prod_type]
    simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_mul, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end SymPlGH.Evaluation.Odd.Codes
