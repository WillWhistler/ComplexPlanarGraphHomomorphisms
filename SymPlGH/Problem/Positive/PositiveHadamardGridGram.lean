module

public import SymPlGH.Problem.ComponentTensorOrthogonality
public import SymPlGH.Problem.CubeMomentBaseline

/-!
# Positive Gram chart of a Hadamard grid

The contraction sums the uniform physical fibres, the Hadamard
component factor, and the independent two-state grid factors.
The normalized parameter of each positive grid factor is strict.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube tensor)
open scoped Classical BigOperators Matrix

variable {e : ℕ}

/-- A scalar multiple of a real cube kernel has a positive Gram
scale determined by the modulus of that scalar. -/
theorem scaledRealCubeGram_entry (c : ℂ) (κ : Fin e → ℝ) (s t : Cube e) :
    let W : Matrix (Cube e) (Cube e) ℂ := fun x y => c * (tensor κ x y : ℂ)
    (W * Wᴴ) s t = (‖c‖ ^ 2 * (∏ i : Fin e, (1 + κ i ^ 2)) * tensor (fun i => cubeGramParameter (κ i)) s t : ℝ) := by
  intro W
  rw [Matrix.mul_apply]
  have entry (z : Cube e) : W s z * Wᴴ z t =
      (c * star c) * ((tensor κ s z * tensor κ t z : ℝ) : ℂ) := by
    rw [Matrix.conjTranspose_apply]
    simp only [W,star_mul,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_mul]
    ring
  rw [Finset.sum_congr rfl (fun z _ => entry z),← Finset.mul_sum,← Complex.ofReal_sum,tensor_gram]
  simp only [Complex.star_def,Complex.mul_conj',Complex.ofReal_mul,Complex.ofReal_pow,mul_assoc]

/-- The diagonal of the physical row Gram. -/
def positiveGridGramDiagonal (width order : ℕ) (c : ℂ) (κ : Fin e → ℝ) : ℝ :=
  (width : ℝ) * order * ‖c‖ ^ 2 * (∏ i : Fin e, (1 + κ i ^ 2))

/-- The positive grid Gram diagonal is positive for positive width and order and nonzero scale. -/
theorem positiveGridGramDiagonal_pos {width order : ℕ} {c : ℂ} (κ : Fin e → ℝ)
    (widthPositive : 0 < width) (orderPositive : 0 < order) (live : c ≠ 0) :
    0 < positiveGridGramDiagonal width order c κ := by
  have hWidth : 0 < (width : ℝ) := Nat.cast_pos.mpr widthPositive
  have hOrder : 0 < (order : ℝ) := Nat.cast_pos.mpr orderPositive
  have hNorm : 0 < ‖c‖ := norm_pos_iff.mpr live
  unfold positiveGridGramDiagonal
  exact mul_pos (mul_pos (mul_pos hWidth hOrder) (pow_pos hNorm _))
    (Finset.prod_pos fun i _ => by positivity)

/-- The exact physical Gram of a component Hadamard times a positive
cube tensor, with all original twin fibres present. -/
theorem positiveHadamardGrid_gram_entry
    {X Y I : Type} [Fintype Y] [Fintype I] [DecidableEq I]
    (M : Matrix X Y ℂ) (left : X → I × Cube e) (right : Y → I × Cube e)
    (width : ℕ) (fibres : ∀ b, Nat.card {y : Y // right y = b} = width)
    (g : X → ℂ) (h : Y → ℂ) (hUnit : ∀ y, h y * star (h y) = 1)
    (A : Matrix I I ℂ) (orthogonal : A * Aᴴ = (Fintype.card I : ℂ) • (1 : Matrix I I ℂ))
    (c : ℂ) (κ : Fin e → ℝ)
    (read : ∀ x y, M x y = g x * A (left x).1 (right y).1 *
      (c * (tensor κ (left x).2 (right y).2 : ℂ)) * h y)
    (x y : X) :
    (M * Mᴴ) x y = if (left x).1 = (left y).1 then
      (g x * star (g y)) * (positiveGridGramDiagonal width (Fintype.card I) c κ *
        tensor (fun i => cubeGramParameter (κ i)) (left x).2 (left y).2 : ℝ) else 0 := by
  let W : Matrix (Cube e) (Cube e) ℂ := fun s t => c * (tensor κ s t : ℂ)
  rw [componentTensor_gram_entry M left right width fibres g h hUnit A W read,orthogonal]
  by_cases same : (left x).1 = (left y).1
  · rw [ite_eq_left same,scaledRealCubeGram_entry]
    simp only [same,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,
      positiveGridGramDiagonal,Complex.ofReal_mul,Complex.ofReal_natCast]
    ring
  · simp only [same,ite_false,Matrix.smul_apply,Matrix.one_apply,smul_zero,zero_mul,mul_zero]

end SymPlGH.TwoSorted
