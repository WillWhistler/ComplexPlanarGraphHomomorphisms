module

public import SymPlGH.Hardness.Ordinary.Channel.Induction
public import SymPlGH.Hardness.Ordinary.Channel.FactorAlgebra

@[expose] public section

attribute [local simp] Function.swap

/-!
# Tensor factors of a level and the lift of binaries

See Lemma 33.6. A **factor** of a level `Top` is a tensor form
`H = D_g (U ⊗ W) D_g` of its matrix, with unit diagonals, whose coordinate
relation "same `W`-label" has an available indicator. A binary `A` of the
factor is carried by `Top` as its **lift** `A ⊗ I_W` (`Factor.lift`): an even
`U`-gadget becomes an even `H`-gadget by putting the `W`-equality in parallel
with a spanning tree, the gauge cancelling at even vertices.

This file proves that the lift commutes with the operations of a level:
parallel and series composition, scalars, support and twin indicators
(`lift_hadamard`, `lift_mul`, `lift_smul`, `lift_supportInd`, `lift_twinInd`),
and computes the positive path and the diamond of a lift
(`lift_bTwoRe`, `lift_diamond`).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Channel

open Matrix SymPlGH.TwoSorted SymPlGH.Core
open scoped BigOperators Matrix Classical Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **A tensor factor** of a level. -/
structure Factor (Top : ChannelLevel ι) (α : Type) [Fintype α] [DecidableEq α] where
  W : Type
  [fW : Fintype W]
  [dW : DecidableEq W]
  [nW : Nonempty W]
  form : TensorForm Top.H α W
  U_diag : ∀ p, form.U p p = 1
  W_diag : ∀ w, form.V w w = 1
  avEq : Top.Av (indicator (Setoid.ker fun y => (form.φ y).2))

attribute [instance] Factor.fW Factor.dW Factor.nW

namespace Factor

variable {Top : ChannelLevel ι} {α : Type} [Fintype α] [DecidableEq α] (F : Factor Top α)

/-- The lift `A ⊗ I_W` of a binary of the factor. -/
def lift (A : Matrix α α ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun y y' => if (F.form.φ y).2 = (F.form.φ y').2 then A (F.form.φ y).1 (F.form.φ y').1
    else 0

/-- The indicator of "same `W`-label". -/
def eqW : Matrix ι ι ℝ := indicator (Setoid.ker fun y => (F.form.φ y).2)

/-- The lift of a matrix on the factor is that matrix on the first coordinates when the second
    coordinates agree, and zero otherwise. -/
theorem lift_apply (A : Matrix α α ℝ) (y y' : ι) :
    F.lift A y y' = if (F.form.φ y).2 = (F.form.φ y').2 then A (F.form.φ y).1 (F.form.φ y').1
      else 0 := rfl

/-- The lift of a matrix, at two points with the same second coordinate, is the entry of the matrix
    at their first coordinates. -/
theorem lift_at (A : Matrix α α ℝ) (a b : α) (w : F.W) :
    F.lift A (F.form.φ.symm (a, w)) (F.form.φ.symm (b, w)) = A a b := by
  simp [lift_apply]

/-- The equality matrix on the second factor is the indicator of equal second coordinates. -/
theorem eqW_apply (y y' : ι) :
    F.eqW y y' = if (F.form.φ y).2 = (F.form.φ y').2 then 1 else 0 := by
  simp only [eqW, indicator, Matrix.of_apply]
  by_cases h : (F.form.φ y).2 = (F.form.φ y').2
  · rw [ite_eq_left (show (Setoid.ker fun y => (F.form.φ y).2) y y' from h), ite_eq_left h]
  · rw [ite_eq_right (show ¬ (Setoid.ker fun y => (F.form.φ y).2) y y' from h), ite_eq_right h]

/-- The lift commutes with entrywise products. -/
theorem lift_hadamard (A B : Matrix α α ℝ) : F.lift (A ⊙ B) = F.lift A ⊙ F.lift B := by
  ext y y'
  simp only [lift_apply, Matrix.hadamard_apply]
  split_ifs <;> simp

/-- The lift commutes with scalar multiplication. -/
theorem lift_smul (c : ℝ) (A : Matrix α α ℝ) : F.lift (c • A) = c • F.lift A := by
  ext y y'
  simp only [lift_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Sums over the colours with a fixed `W`-label. -/
theorem sum_lift_row (A : Matrix α α ℝ) (f : α → ℝ) (y : ι) :
    ∑ y', F.lift A y y' * f (F.form.φ y').1 = ∑ b, A (F.form.φ y).1 b * f b := by
  rw [← F.form.φ.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single (F.form.φ y).2]
  · refine Finset.sum_congr rfl fun b _ => ?_
    simp [lift_apply]
  · intro w _ hw
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [lift_apply, Ne.symm hw]
  · simp

/-- The lift commutes with matrix multiplication. -/
theorem lift_mul (A B : Matrix α α ℝ) : F.lift (A * B) = F.lift A * F.lift B := by
  ext y y'
  simp only [Matrix.mul_apply]
  rw [← F.form.φ.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single (F.form.φ y).2]
  · simp only [lift_apply, Equiv.apply_symm_apply, Matrix.mul_apply, ite_true]
    split_ifs with h
    · rfl
    · simp
  · intro w _ hw
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [lift_apply, Ne.symm hw]
  · simp

/-- The lift of the support indicator of a matrix is the support indicator of its lift. -/
theorem lift_supportInd (A : Matrix α α ℝ) : F.lift (supportInd A) = supportInd (F.lift A) := by
  ext y y'
  simp only [lift_apply, supportInd, Matrix.of_apply]
  split_ifs <;> simp_all

/-- For `c ≠ 0`, the lift of the `c`-twin indicator of a matrix is the `c`-twin indicator of its
    lift. -/
theorem lift_twinInd (A : Matrix α α ℝ) {c : ℝ} (hc : c ≠ 0) :
    F.lift (twinInd A c) = twinInd (F.lift A) c := by
  ext y y'
  simp only [lift_apply, twinInd, Matrix.of_apply]
  split_ifs with h1 h2 h3 <;> first | rfl | exact absurd h3.symm hc

/-- The lift of a nonnegative matrix is nonnegative. -/
theorem lift_nonneg {A : Matrix α α ℝ} (h : ∀ a b, 0 ≤ A a b) (y y' : ι) : 0 ≤ F.lift A y y' := by
  simp only [lift_apply]; split_ifs <;> simp [h]

/-- The lift of a symmetric matrix is symmetric. -/
theorem lift_isSymm {A : Matrix α α ℝ} (h : A.IsSymm) : (F.lift A).IsSymm := by
  ext y y'
  simp only [Matrix.transpose_apply, lift_apply]
  by_cases hw : (F.form.φ y).2 = (F.form.φ y').2
  · rw [ite_eq_left hw, ite_eq_left hw.symm, h.apply]
  · rw [ite_eq_right hw, ite_eq_right (fun h' => hw h'.symm)]

/-- The lift of a matrix is its Kronecker product with the identity, reindexed by the tensor form. -/
theorem lift_eq_submatrix (A : Matrix α α ℝ) :
    F.lift A = (A ⊗ₖ (1 : Matrix F.W F.W ℝ)).submatrix F.form.φ F.form.φ := by
  ext y y'
  simp only [lift_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- The lift of a positive semidefinite matrix is positive semidefinite. -/
theorem lift_posSemidef {A : Matrix α α ℝ} (h : A.PosSemidef) : (F.lift A).PosSemidef := by
  rw [lift_eq_submatrix]
  exact (h.kronecker Matrix.PosSemidef.one).submatrix _

/-- The lift of a matrix with constant diagonal `c` has constant diagonal `c`. -/
theorem lift_diag {A : Matrix α α ℝ} {c : ℝ} (h : ∀ a, A a a = c) (y : ι) : F.lift A y y = c := by
  simp [lift_apply, h]

/-- A row sum of the lift is the corresponding row sum of the matrix. -/
theorem lift_rowSum (A : Matrix α α ℝ) (y : ι) :
    ∑ y', F.lift A y y' = ∑ b, A (F.form.φ y).1 b := by
  have := F.sum_lift_row A (fun _ => 1) y
  simpa using this

/-! ### The factors are Hadamard; the positive path and the diamond of a lift -/

/-- The first tensor factor is a symmetric Hadamard matrix. -/
theorem U_props [Nonempty α] : F.form.U.IsHadamard ∧ ∀ p p', F.form.U p p' = F.form.U p' p :=
  F.form.left_props Top.hadamard Top.symm Top.diag F.U_diag F.W_diag

/-- The second tensor factor is a symmetric Hadamard matrix. -/
theorem w_props [Nonempty α] : F.form.V.IsHadamard ∧ ∀ w w', F.form.V w w' = F.form.V w' w :=
  F.form.swap.left_props Top.hadamard Top.symm Top.diag F.W_diag F.U_diag

/-- The top matrix is the gauged reindexed Kronecker product of the two factors. -/
theorem formula_gauge :
    Top.H = gauge 1 F.form.g ((F.form.U ⊗ₖ F.form.V).submatrix F.form.φ F.form.φ) := by
  ext y y'
  simp only [gauge, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, one_mul,
    F.form.formula y y']
  ring

/-- The positive path of the top matrix is the product of the paths of the two factors. -/
theorem bTwo_top (y y' : ι) :
    bTwo Top.H y y' = bTwo F.form.U (F.form.φ y).1 (F.form.φ y').1 *
      bTwo F.form.V (F.form.φ y).2 (F.form.φ y').2 := by
  have hg : ∀ y, star (F.form.g y) * F.form.g y = 1 := fun y => by
    rw [F.form.star_g, F.form.g_sq]
  rw [congrArg (fun M => bTwo M y y') F.formula_gauge, bTwo_gauge (by simp) hg, bTwo_submatrix,
    bTwo_kronecker]

/-- The lift of the real channel binary of the factor is the real channel binary of the level
    restricted to equal second coordinates. -/
theorem lift_bTwoRe [Nonempty α] : F.lift (bTwoRe F.form.U) = bTwoRe Top.H ⊙ F.eqW := by
  obtain ⟨hW, sW⟩ := F.w_props
  ext y y'
  simp only [lift_apply, Matrix.hadamard_apply, eqW_apply, bTwoRe, Matrix.of_apply]
  rw [F.bTwo_top y y']
  by_cases hw : (F.form.φ y).2 = (F.form.φ y').2
  · rw [ite_eq_left hw, ite_eq_left hw, hw, bTwo_self_general hW sW F.W_diag, mul_one, mul_one]
  · rw [ite_eq_right hw, ite_eq_right hw, mul_zero]

/-- A double sum against a lift runs over pairs with a common `W`-label. -/
theorem sum_lift_two (A : Matrix α α ℝ) (G : ι → ι → ℂ) :
    ∑ a, ∑ b, (F.lift A a b : ℂ) * G a b =
      ∑ p, ∑ p', (A p p' : ℂ) * ∑ w, G (F.form.φ.symm (p, w)) (F.form.φ.symm (p', w)) := by
  have inner : ∀ a, ∑ b, (F.lift A a b : ℂ) * G a b =
      ∑ p', (A (F.form.φ a).1 p' : ℂ) * G a (F.form.φ.symm (p', (F.form.φ a).2)) := by
    intro a
    rw [← F.form.φ.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p' _ => ?_
    rw [Finset.sum_eq_single (F.form.φ a).2]
    · simp [lift_apply]
    · intro w' _ hw'; simp [lift_apply, Ne.symm hw']
    · simp
  simp only [inner]
  rw [← F.form.φ.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]

/-- A diamond term of the top matrix factors through the first tensor factor. -/
theorem diamond_term [Nonempty α] (p p' : α) (w : F.W) (j l : ι) :
    (Top.H (F.form.φ.symm (p, w)) j * star (Top.H (F.form.φ.symm (p', w)) j)) *
        star (Top.H (F.form.φ.symm (p, w)) l * star (Top.H (F.form.φ.symm (p', w)) l)) =
      (F.form.U p (F.form.φ j).1 * star (F.form.U p' (F.form.φ j).1)) *
        star (F.form.U p (F.form.φ l).1 * star (F.form.U p' (F.form.φ l).1)) := by
  obtain ⟨hW, -⟩ := F.w_props
  simp only [F.form.formula, Equiv.apply_symm_apply, star_mul', star_star, F.form.star_g]
  set gA := F.form.g (F.form.φ.symm (p, w))
  set gB := F.form.g (F.form.φ.symm (p', w))
  set gJ := F.form.g j
  set gL := F.form.g l
  set w1 := F.form.V w (F.form.φ j).2
  set w2 := F.form.V w (F.form.φ l).2
  have hA : gA * gA = 1 := F.form.g_sq _
  have hB : gB * gB = 1 := F.form.g_sq _
  have hJ : gJ * gJ = 1 := F.form.g_sq _
  have hL : gL * gL = 1 := F.form.g_sq _
  have h1 : star w1 * w1 = 1 := Unitary.star_mul_self_of_mem (hW.apply_mem _ _)
  have h2 : star w2 * w2 = 1 := Unitary.star_mul_self_of_mem (hW.apply_mem _ _)
  set T := F.form.U p (F.form.φ j).1 * star (F.form.U p' (F.form.φ j).1) *
    (star (F.form.U p (F.form.φ l).1) * F.form.U p' (F.form.φ l).1)
  linear_combination T * (gB * gB * (gJ * gJ) * (gL * gL) * (star w1 * w1) * (star w2 * w2)) * hA +
    T * ((gJ * gJ) * (gL * gL) * (star w1 * w1) * (star w2 * w2)) * hB +
    T * ((gL * gL) * (star w1 * w1) * (star w2 * w2)) * hJ +
    T * ((star w1 * w1) * (star w2 * w2)) * hL + T * (star w2 * w2) * h1 + T * h2

/-- **The diamond of a lift**: `Δ_H(A ⊗ I) = |W| · Δ_U(A) ⊗ J`. -/
theorem diamond_lift [Nonempty α] (A : Matrix α α ℝ) (j l : ι) :
    realOppositeDiamond Top.H (F.lift A) j l =
      Fintype.card F.W * realOppositeDiamond F.form.U A (F.form.φ j).1 (F.form.φ l).1 := by
  have e : oppositeDiamond Top.H (F.lift A) j l =
      Fintype.card F.W * oppositeDiamond F.form.U A (F.form.φ j).1 (F.form.φ l).1 := by
    rw [oppositeDiamond_apply, oppositeDiamond_apply]
    have reassoc : ∀ (x y z : ℂ), x * y * z = x * (y * z) := fun x y z => mul_assoc x y z
    simp only [reassoc (F.lift A _ _ : ℂ)]
    rw [F.sum_lift_two A (fun a b => (Top.H a j * star (Top.H b j)) * star (Top.H a l *
      star (Top.H b l)))]
    simp only [F.diamond_term, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
    ring
  simp only [realOppositeDiamond, e]
  rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]

end Factor

end SymPlGH.Hardness.Ordinary.Channel
