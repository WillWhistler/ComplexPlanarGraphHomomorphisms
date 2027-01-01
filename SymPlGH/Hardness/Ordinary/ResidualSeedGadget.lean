module

public import SymPlGH.Hardness.Ordinary.ResidualCrossGadget

@[expose] public section

attribute [local simp] Function.swap

/-!
# The width-two seed atom of the outer-class sums

The right atom of the seed `[a₀ = a₃][a₁ = a₂] N(a₀, a₁)` on two strands,
read on the boundary `o₀ b₀ o₁ b₁ o₂ b₂ o₃ b₃`, where `N` sums an available
binary `Y` over pairs of `E`-classes. It is the width-two crossing with its
projected square replaced by a plane tree with the same four spokes: two
private vertices `u`, `v` joined by a `Y`-edge, with `E`-edges `o₀ u`,
`w₂ u`, `w₀ v` and `w₁ v`.

* `glued`: any four-port core glued at three junctions to the three
  base/outer squares of the crossing; `glued_eq` evaluates the squares.
* `seedCore`, `seedGadget`: the tree core and the seed atom.
* `seedGadget_eq`: the value is
  `a⁶ e⁹ [b₀ ~X b₁][b₁ ~X b₂][b₂ ~X b₃][o₀ ~E o₃][o₁ ~E o₂] outerSum E Y o₀ o₁`,
  with `outerSum E Y z z' = ∑_{u ~E z, v ~E z'} Y(u, v)`.
* `outerSumR`: the same sum for a real binary; it is symmetric and
  nonnegative for a symmetric nonnegative `Y`, and for a positive
  semidefinite `Y` a nonzero entry has a nonzero diagonal
  (`outerSumR_diag_ne_zero`).
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Outer

open Matrix SymPlGH.TwoSorted SymPlGH.Core
open scoped BigOperators Matrix ComplexConjugate Classical

variable {ι : Type} [Fintype ι]

/-- A four-port core glued at three junctions to the base/outer squares of
the crossing. -/
def glued (H : Matrix ι ι ℂ) (X E : Setoid ι) (Q : ι → ι → ι → ι → ℂ) (o b : Fin 4 → ι) : ℂ :=
  ∑ w₀, ∑ w₁, ∑ w₂, Q (o 0) w₀ w₁ w₂ *
    (baseOuterSquare H X E (b 0) (o 1) (b 1) w₀ * baseOuterSquare H X E (b 1) (o 2) (b 2) w₁ *
      baseOuterSquare H X E (b 2) (o 3) (b 3) w₂)

/-- The `O/O` crossing gadget is the glued binary with the projected square. -/
theorem crossOOGadget_eq_glued (H : Matrix ι ι ℂ) (X E : Setoid ι) (o b : Fin 4 → ι) :
    crossOOGadget H X E o b = glued H X E (projectedSquare H E) o b := rfl

/-- The tree core: `Y`-edge `u v`, `E`-edges `z₁ u`, `z₄ u`, `z₂ v`, `z₃ v`. -/
def seedCore (E : Setoid ι) (Y : Matrix ι ι ℂ) (z₁ z₂ z₃ z₄ : ι) : ℂ :=
  ∑ u, ∑ v, edgeInd E z₁ u * edgeInd E z₄ u * (edgeInd E z₂ v * edgeInd E z₃ v) * Y u v

/-- **The seed atom of width two.** -/
def seedGadget (H : Matrix ι ι ℂ) (X E : Setoid ι) (Y : Matrix ι ι ℂ) (o b : Fin 4 → ι) : ℂ :=
  glued H X E (seedCore E Y) o b

/-- The sum of a binary over a pair of classes. -/
def outerSum (E : Setoid ι) (Y : Matrix ι ι ℂ) (z z' : ι) : ℂ :=
  ∑ u, ∑ v, edgeInd E z u * edgeInd E z' v * Y u v

omit [Fintype ι] in
/-- The edge indicator of a relation is symmetric. -/
theorem edgeInd_symm (S : Setoid ι) (u v : ι) : edgeInd S u v = edgeInd S v u := by
  unfold edgeInd
  by_cases h : S.r u v
  · rw [ite_eq_left h, ite_eq_left (S.symm h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (S.symm h'))]

/-- `outerSum` depends on its arguments only through their classes. -/
theorem outerSum_congr (E : Setoid ι) (Y : Matrix ι ι ℂ) {z₁ z₂ z₁' z₂' : ι} (h₁ : E.r z₁ z₁')
    (h₂ : E.r z₂ z₂') : outerSum E Y z₁ z₂ = outerSum E Y z₁' z₂' := by
  have t : ∀ {z z'} (hz : E.r z z') (u : ι), edgeInd E z u = edgeInd E z' u := by
    intro z z' hz u
    unfold edgeInd
    by_cases hu : E.r z u
    · rw [ite_eq_left hu, ite_eq_left (E.trans (E.symm hz) hu)]
    · rw [ite_eq_right hu, ite_eq_right (fun h' => hu (E.trans hz h'))]
  unfold outerSum
  simp_rw [t h₁, t h₂]

/-- A triple sum may be taken with the first index innermost. -/
theorem sum_comm3 (g : ι → ι → ι → ℂ) :
    ∑ a, ∑ u, ∑ v, g a u v = ∑ u, ∑ v, ∑ a, g a u v := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_comm

/-- A fivefold sum may be taken with the last two indices outermost. -/
theorem sum_five_comm (f : ι → ι → ι → ι → ι → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ u, ∑ v, f a b c u v = ∑ u, ∑ v, ∑ a, ∑ b, ∑ c, f a b c u v := by
  rw [show (∑ a, ∑ b, ∑ c, ∑ u, ∑ v, f a b c u v) = ∑ a, ∑ b, ∑ u, ∑ v, ∑ c, f a b c u v from
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      sum_comm3 (fun c u v => f a b c u v)]
  rw [show (∑ a, ∑ b, ∑ u, ∑ v, ∑ c, f a b c u v) = ∑ a, ∑ u, ∑ v, ∑ b, ∑ c, f a b c u v from
    Finset.sum_congr rfl fun a _ => sum_comm3 (fun b u v => ∑ c, f a b c u v)]
  exact sum_comm3 (fun a u v => ∑ b, ∑ c, f a b c u v)

/-- The sum of a real binary over a pair of classes. -/
def outerSumR (E : Setoid ι) (Y : Matrix ι ι ℝ) (z z' : ι) : ℝ :=
  ∑ u, ∑ v, (if E.r z u then (1 : ℝ) else 0) * (if E.r z' v then (1 : ℝ) else 0) * Y u v

/-- The outer sum of a real matrix, viewed in `ℂ`, is the real outer sum. -/
theorem outerSum_ofReal (E : Setoid ι) (Y : Matrix ι ι ℝ) (z z' : ι) :
    outerSum E (Y.map (fun r => (r : ℂ))) z z' = (outerSumR E Y z z' : ℂ) := by
  unfold outerSum outerSumR edgeInd
  push_cast
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [Matrix.map_apply]
  split_ifs <;> simp

/-- The class indicator vector. -/
def classVec (E : Setoid ι) (z : ι) : ι → ℝ := fun u => if E.r z u then 1 else 0

/-- The outer sum is the bilinear form of the matrix on the two class vectors. -/
theorem outerSumR_eq_dot (E : Setoid ι) (Y : Matrix ι ι ℝ) (z z' : ι) :
    outerSumR E Y z z' = classVec E z ⬝ᵥ (Y *ᵥ classVec E z') := by
  unfold outerSumR classVec
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  ring

/-- The outer sum of a symmetric matrix is symmetric. -/
theorem outerSumR_symm (E : Setoid ι) {Y : Matrix ι ι ℝ} (hY : Y.IsSymm) (z z' : ι) :
    outerSumR E Y z z' = outerSumR E Y z' z := by
  unfold outerSumR
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  rw [show Y u v = Y v u from by
    have := congrFun (congrFun hY v) u
    simpa [Matrix.transpose_apply] using this]
  ring

/-- The outer sum of a nonnegative matrix is nonnegative. -/
theorem outerSumR_nonneg (E : Setoid ι) {Y : Matrix ι ι ℝ} (hY : ∀ u v, 0 ≤ Y u v) (z z' : ι) :
    0 ≤ outerSumR E Y z z' := by
  unfold outerSumR
  refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
  refine mul_nonneg (mul_nonneg ?_ ?_) (hY u v) <;> split_ifs <;> norm_num

/-- **A nonzero entry has a nonzero diagonal** at a positive semidefinite
symmetric `Y`. -/
theorem outerSumR_diag_ne_zero (E : Setoid ι) {Y : Matrix ι ι ℝ} (hY : Y.PosSemidef) (hS : Y.IsSymm)
    {z z' : ι} (h : outerSumR E Y z z' ≠ 0) : outerSumR E Y z z ≠ 0 := by
  intro h0
  have hz : Y *ᵥ classVec E z = 0 := by
    have := (hY.dotProduct_mulVec_zero_iff (x := classVec E z)).mp
    apply this
    rw [outerSumR_eq_dot] at h0
    simpa using h0
  apply h
  rw [outerSumR_symm E hS, outerSumR_eq_dot, hz, dotProduct_zero]

section Hadamard

variable [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.IsHadamard) (X : Setoid ι)

/-- **The base/outer squares of a glued core**: the block factor times
`(e² a²)³` times the core with its junctions tied to `o₁, o₂, o₃`. -/
theorem glued_eq (a e : ℕ) (wX : ClassAverageWidth X a)
    (wE : ClassAverageWidth (hadamardColumnDual H hH X) e) (sat : a * e = Fintype.card ι)
    (Q : ι → ι → ι → ι → ℂ) (o b : Fin 4 → ι) :
    glued H X (hadamardColumnDual H hH X) Q o b =
      (if X.r (b 0) (b 1) ∧ X.r (b 1) (b 2) ∧ X.r (b 2) (b 3) then
        ((e : ℂ) ^ 2 * a * a) ^ 3 else 0) *
      ∑ w₀, ∑ w₁, ∑ w₂, Q (o 0) w₀ w₁ w₂ *
        (edgeInd (hadamardColumnDual H hH X) (o 1) w₀ *
          edgeInd (hadamardColumnDual H hH X) (o 2) w₁ *
          edgeInd (hadamardColumnDual H hH X) (o 3) w₂) := by
  unfold glued
  simp_rw [baseOuterSquare_eq hH X a e wX wE sat]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w₀ _ => Finset.sum_congr rfl fun w₁ _ =>
    Finset.sum_congr rfl fun w₂ _ => ?_
  simp only [ite_and_eq, edgeInd]
  ring

/-- **The value of the seed atom**. -/
theorem seedGadget_eq (a e : ℕ) (wX : ClassAverageWidth X a)
    (wE : ClassAverageWidth (hadamardColumnDual H hH X) e) (sat : a * e = Fintype.card ι)
    (Y : Matrix ι ι ℂ) (o b : Fin 4 → ι) :
    seedGadget H X (hadamardColumnDual H hH X) Y o b =
      if X.r (b 0) (b 1) ∧ X.r (b 1) (b 2) ∧ X.r (b 2) (b 3) ∧
        (hadamardColumnDual H hH X).r (o 0) (o 3) ∧ (hadamardColumnDual H hH X).r (o 1) (o 2) then
        (a : ℂ) ^ 6 * (e : ℂ) ^ 9 * outerSum (hadamardColumnDual H hH X) Y (o 0) (o 1) else 0 := by
  unfold seedGadget
  rw [glued_eq hH X a e wX wE sat]
  set E := hadamardColumnDual H hH X with hE
  -- the junction sums
  have junction : ∀ z t : ι, ∑ w, edgeInd E w t * edgeInd E z w = (e : ℂ) * edgeInd E z t := by
    intro z t
    have h1 : ∀ w, edgeInd E w t * edgeInd E z w = edgeInd E t w * edgeInd E z w := fun w => by
      rw [edgeInd_symm E w t]
    simp_rw [h1]
    rw [sum_edgeInd_pair E e wE t z]
    unfold edgeInd
    by_cases h : E.r t z
    · have h' : E.r z t := E.symm h
      simp [h, h']
    · have h' : ¬ E.r z t := fun h'' => h (E.symm h'')
      simp [h, h']
  have core : (∑ w₀, ∑ w₁, ∑ w₂, seedCore E Y (o 0) w₀ w₁ w₂ *
      (edgeInd E (o 1) w₀ * edgeInd E (o 2) w₁ * edgeInd E (o 3) w₂)) =
      (e : ℂ) ^ 3 * ∑ u, ∑ v, edgeInd E (o 0) u * edgeInd E (o 3) u *
        (edgeInd E (o 1) v * edgeInd E (o 2) v) * Y u v := by
    unfold seedCore
    have step : ∀ w₀ w₁ w₂, (∑ u, ∑ v, edgeInd E (o 0) u * edgeInd E w₂ u *
        (edgeInd E w₀ v * edgeInd E w₁ v) * Y u v) *
        (edgeInd E (o 1) w₀ * edgeInd E (o 2) w₁ * edgeInd E (o 3) w₂) =
        ∑ u, ∑ v, (edgeInd E (o 0) u * Y u v) * (edgeInd E w₀ v * edgeInd E (o 1) w₀) *
          (edgeInd E w₁ v * edgeInd E (o 2) w₁) * (edgeInd E w₂ u * edgeInd E (o 3) w₂) := by
      intro w₀ w₁ w₂
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    simp_rw [step]
    -- move the junction sums inside
    have swap : (∑ w₀, ∑ w₁, ∑ w₂, ∑ u, ∑ v, (edgeInd E (o 0) u * Y u v) *
        (edgeInd E w₀ v * edgeInd E (o 1) w₀) * (edgeInd E w₁ v * edgeInd E (o 2) w₁) *
        (edgeInd E w₂ u * edgeInd E (o 3) w₂)) =
        ∑ u, ∑ v, (edgeInd E (o 0) u * Y u v) * (∑ w₀, edgeInd E w₀ v * edgeInd E (o 1) w₀) *
          (∑ w₁, edgeInd E w₁ v * edgeInd E (o 2) w₁) *
          (∑ w₂, edgeInd E w₂ u * edgeInd E (o 3) w₂) := by
      rw [sum_five_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
    rw [swap]
    simp_rw [junction]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [core]
  -- the tree: classes of the spokes
  have tree : (∑ u, ∑ v, edgeInd E (o 0) u * edgeInd E (o 3) u *
      (edgeInd E (o 1) v * edgeInd E (o 2) v) * Y u v) =
      (if E.r (o 0) (o 3) ∧ E.r (o 1) (o 2) then outerSum E Y (o 0) (o 1) else 0) := by
    by_cases h03 : E.r (o 0) (o 3)
    · by_cases h12 : E.r (o 1) (o 2)
      · rw [ite_eq_left ⟨h03, h12⟩]
        unfold outerSum
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        unfold edgeInd
        by_cases hu : E.r (o 0) u <;> by_cases hv : E.r (o 1) v
        · simp [hu, hv, E.trans (E.symm h03) hu, E.trans (E.symm h12) hv]
        · simp [hu, hv]
        · simp [hu]
        · simp [hu]
      · rw [ite_eq_right (fun h => h12 h.2)]
        refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
        unfold edgeInd
        by_cases hv : E.r (o 1) v
        · have : ¬ E.r (o 2) v := fun h' => h12 (E.trans hv (E.symm h'))
          simp [this]
        · simp [hv]
    · rw [ite_eq_right (fun h => h03 h.1)]
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
      unfold edgeInd
      by_cases hu : E.r (o 0) u
      · have : ¬ E.r (o 3) u := fun h' => h03 (E.trans hu (E.symm h'))
        simp [this]
      · simp [hu]
  rw [tree]
  by_cases h1 : X.r (b 0) (b 1) <;> by_cases h2 : X.r (b 1) (b 2) <;>
    by_cases h3 : X.r (b 2) (b 3) <;> by_cases h4 : E.r (o 0) (o 3) <;> by_cases h5 : E.r (o 1) (o 2)
  all_goals simp only [h1, h2, h3, h4, h5, and_self, and_true, and_false,
    ite_true, ite_false, mul_zero, zero_mul]
  ring

end Hadamard

end SymPlGH.Hardness.Ordinary.Outer
