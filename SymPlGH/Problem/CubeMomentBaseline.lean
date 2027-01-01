module

public import SymPlGH.Problem.Directed.DirectedCubePathPolynomial
public import PlanarHom.BooleanMatrix

/-!
# Positive cube baseline for a moment weight test

Contracting two copies of the normed cross interaction over a
uniform cube of right twins gives a positive Ising tensor with a
constant diagonal. Its parameters stay in the open unit interval,
so its rows identify the cube sites exactly.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean
open scoped BigOperators Classical

variable {d : ℕ}

/-- The tensor of the weights `τ ^ weights i` at `(x, y)` is `τ` to the weighted Hamming distance
    of `x` and `y`. -/
theorem tensor_weightedHamming (τ : ℝ) (weights : Fin d → ℕ) (x y : Cube d) :
    tensor (fun i => τ ^ weights i) x y = τ ^ cubeWeightDistance weights x y := by
  unfold tensor cubeWeightDistance
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : x i = y i <;> simp [W, h]

/-- The normalized off-diagonal coefficient after a two-edge cube contraction. -/
def cubeGramParameter (ρ : ℝ) : ℝ :=
  2 * ρ / (1 + ρ ^ 2)

/-- A positive interaction different from one gives a strict normalized Gram parameter. -/
theorem cubeGramParameter_strict {ρ : ℝ} (positive : 0 < ρ) (different : ρ ≠ 1) :
    0 < cubeGramParameter ρ ∧ cubeGramParameter ρ < 1 := by
  unfold cubeGramParameter
  have denom : 0 < 1 + ρ ^ 2 := by positivity
  refine ⟨by positivity, (div_lt_one denom).mpr ?_⟩
  have square : 0 < (ρ - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr different)
  linarith

private theorem gram_bit (ρ : ℝ) (x y : Bool) :
    (∑ z : Bool, W ρ x z * W ρ y z) =
      (1 + ρ ^ 2) * W (cubeGramParameter ρ) x y := by
  have live : (1 + ρ ^ 2) ≠ 0 := by positivity
  cases x <;> cases y <;> simp [W, cubeGramParameter] <;> field_simp [live] <;> ring

/-- Contract a pair of cube kernels over an unweighted full cube. -/
theorem tensor_gram (ρ : Fin d → ℝ) (x y : Cube d) :
    (∑ z : Cube d, tensor ρ x z * tensor ρ y z) =
      (∏ i, (1 + ρ i ^ 2)) * tensor (fun i => cubeGramParameter (ρ i)) x y := by
  unfold tensor
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => W (ρ i) (x i) b * W (ρ i) (y i) b)]
  simp only [gram_bit, Finset.prod_mul_distrib]

/-- Squared same-shore row Gram of a positive cross tensor. -/
def cubeMomentBaseline {r : ℕ} {Y : Type} [Fintype Y]
    (right : Fin r ≃ Cube d × Y) (ρ : Fin d → ℝ) (x y : Cube d) : ℝ :=
  (∑ z : Fin r, tensor ρ x (right z).1 * tensor ρ y (right z).1) ^ 2

/-- The cube moment baseline is a positive constant times the tensor of squared Gram parameters. -/
theorem cubeMomentBaseline_tensor {r : ℕ} {Y : Type} [Fintype Y]
    (right : Fin r ≃ Cube d × Y) (ρ : Fin d → ℝ) (x y : Cube d) :
    cubeMomentBaseline right ρ x y =
      ((Fintype.card Y : ℝ) * ∏ i, (1 + ρ i ^ 2)) ^ 2 *
        tensor (fun i => cubeGramParameter (ρ i) ^ 2) x y := by
  unfold cubeMomentBaseline
  rw [Fintype.sum_equiv right _ (fun p => tensor ρ x p.1 * tensor ρ y p.1) (by simp),
    Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, tensor_gram, tensor_pow]
  ring

/-- The baseline is positive and has positive constant diagonal and
pairwise distinct cube rows. -/
theorem cubeMomentBaseline_properties {r : ℕ} {Y : Type} [Fintype Y] [Nonempty Y]
    (right : Fin r ≃ Cube d × Y) (ρ : Fin d → ℝ)
    (positive : ∀ i, 0 < ρ i) (less : ∀ i, ρ i < 1) :
    (∀ x y, 0 < cubeMomentBaseline right ρ x y) ∧
      (∀ x y, cubeMomentBaseline right ρ x y = cubeMomentBaseline right ρ y x) ∧
      (∃ diagonal : ℝ, 0 < diagonal ∧ ∀ x, cubeMomentBaseline right ρ x x = diagonal) ∧
      Function.Injective (cubeMomentBaseline right ρ) := by
  let a := ((Fintype.card Y : ℝ) * ∏ i, (1 + ρ i ^ 2)) ^ 2
  have aPos : 0 < a := by
    have card : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
    unfold a
    positivity
  let p (i : Fin d) := cubeGramParameter (ρ i)^2
  have pp (i : Fin d) : 0 < p i := pow_pos (cubeGramParameter_strict (positive i) (less i).ne).1 _
  have pl (i : Fin d) : p i < 1 := by
    have h := cubeGramParameter_strict (positive i) (less i).ne
    exact pow_lt_one₀ h.1.le h.2 (by decide)
  have chart (x y : Cube d) : cubeMomentBaseline right ρ x y = a * tensor p x y :=
    cubeMomentBaseline_tensor right ρ x y
  refine ⟨fun x y => ?_, fun x y => ?_, ⟨a, aPos, fun x => ?_⟩, ?_⟩
  · rw [chart]
    exact mul_pos aPos (tensor_pos pp _ _)
  · rw [chart, chart y, tensor_symm]
  · simp only [chart, tensor_diag, mul_one]
  · intro x y equal
    apply tensor_rows_injective pp (fun i => (pl i).ne)
    funext z
    have h := congrFun equal z
    rw [chart, chart] at h
    exact mul_left_cancel₀ aPos.ne' h

end SymPlGH.TwoSorted
