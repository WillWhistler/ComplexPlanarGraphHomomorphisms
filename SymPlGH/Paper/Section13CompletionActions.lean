module

public import SymPlGH.Evaluation.Odd.Record.RightAction

/-!
# Lemma 13.25(a): the completion commutes with both actions

The algebra `𝒩` of numberings has coordinates `Λ`, product `A.mul` and unit `A.unit`; it is
associative with a two-sided unit. A numbering is adjoined to a wire `Y` through a passage
`c_Y : 𝒩 ⊗ Y → Y ⊗ 𝒩` that carries the unit across and satisfies the product law (Lemma 13.19(a)).
On `𝒩 ⊗ Y` the algebra acts from the left by its product and from the right by
`(η ⊗ y) · η' = ∑_j η η'_j ⊗ y_j`, where `c_Y^{-1}(y ⊗ η') = ∑_j η'_j ⊗ y_j` (`numberedRightAct`).
On the source `𝒩 ⊗ 𝒩 ⊗ Y` of a completion the left action is on the first factor and the right
action is that of `𝒩 ⊗ Y` on the last two factors.

`completion_actions`: the completion `f̂` of a map `f : Y → V` commutes with both actions, it is
the only such map with `f̂(1 ⊗ 1 ⊗ y) = 1 ⊗ f(y)`, and if `f` commutes with the passages then
`f̂(η ⊗ η' ⊗ y) = η η' ⊗ f(y)`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open Matrix SymPlGH.Evaluation.Odd.Record
open scoped Kronecker BigOperators

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
variable {Y V : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]

/-- The right action of `𝒩` on `𝒩 ⊗ Y`: `(η ⊗ y) · z = ∑_j η z_j ⊗ y_j` where
`c_Y^{-1}(y ⊗ z) = ∑_j z_j ⊗ y_j`. -/
def numberedRightAct (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜) (z : Λ → 𝕜) :
    Matrix (Λ × Y) (Λ × Y) 𝕜 :=
  Matrix.of fun p q => ∑ s, A.mul p.1 (q.1, s) * ∑ t, P.cinv (s, p.2) (q.2, t) * z t

/-- The left action of `x` on the source `𝒩 ⊗ 𝒩 ⊗ Y` of a completion (on the first factor). -/
def edgeLeftAct (A : RegAlgebra Λ 𝕜) (x : Λ → 𝕜) : Matrix ((Λ × Λ) × Y) ((Λ × Λ) × Y) 𝕜 :=
  (leftMulR A x ⊗ₖ (1 : Matrix Λ Λ 𝕜)) ⊗ₖ (1 : Matrix Y Y 𝕜)

/-- The right action of `z` on the source `𝒩 ⊗ 𝒩 ⊗ Y` of a completion: that of `𝒩 ⊗ Y` on the
last two factors. -/
def edgeRightAct (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜) (z : Λ → 𝕜) :
    Matrix ((Λ × Λ) × Y) ((Λ × Λ) × Y) 𝕜 :=
  Matrix.of fun p q => if p.1.1 = q.1.1 then numberedRightAct A P z (p.1.2, p.2) (q.1.2, q.2) else 0

/-- The vectors `1 ⊗ 1 ⊗ y`, as the columns of a matrix. -/
def edgeUnits (A : RegAlgebra Λ 𝕜) : Matrix ((Λ × Λ) × Y) Y 𝕜 :=
  Matrix.of fun p y => if p.2 = y then A.unit p.1.1 * A.unit p.1.2 else 0

/-- The vectors `1 ⊗ y`, as the columns of a matrix. -/
def unitCols (A : RegAlgebra Λ 𝕜) : Matrix (Λ × Y) Y 𝕜 :=
  Matrix.of fun p y => if p.2 = y then A.unit p.1 else 0

/-- The vectors `y ⊗ 1`, as the columns of a matrix. -/
def unitColsRight (A : RegAlgebra Λ 𝕜) : Matrix (Y × Λ) Y 𝕜 :=
  Matrix.of fun p y => if p.1 = y then A.unit p.2 else 0

theorem passRightAct_eq_numbered (A : RegAlgebra Λ 𝕜) (hA : A.Assoc)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (P : RefPassage Λ Y 𝕜) (hP : P.PassLeft A) (hU : P.PassUnit A) (z : Λ → 𝕜) :
    passRightAct A P z = numberedRightAct A P z := by
  ext ⟨b', y'⟩ ⟨b, y⟩
  rw [rightAct_text A hA P hP hU hmu]
  rfl

theorem c_mul_unitCols (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜) (hU : P.PassUnit A) :
    P.c * unitCols A = unitColsRight A := by
  ext ⟨y', v⟩ y
  simp only [Matrix.mul_apply, unitCols, unitColsRight, Matrix.of_apply, Fintype.sum_prod_type,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← hU y' v y]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem cinv_mul_unitColsRight (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜) (hU : P.PassUnit A) :
    P.cinv * unitColsRight A = unitCols A := by
  rw [← c_mul_unitCols A P hU, ← Matrix.mul_assoc, P.cinv_c, Matrix.one_mul]

/-- A right-linear map is determined by its values at the vectors `1 ⊗ y`. -/
theorem rightLin_eq_of_unitCols (A : RegAlgebra Λ 𝕜)
    (hlu : ∀ i b, ∑ a, A.unit a * A.mul i (a, b) = if i = b then 1 else 0)
    (PY : RefPassage Λ Y 𝕜) (PV : RefPassage Λ V 𝕜) (hU : PY.PassUnit A)
    {Z Z' : Matrix (Λ × V) (Λ × Y) 𝕜} (hZ : RightLin A PY PV Z) (hZ' : RightLin A PY PV Z')
    (h : Z * unitCols (Y := Y) A = Z' * unitCols (Y := Y) A) : Z = Z' := by
  set D := Z - Z' with hD
  have hDl : RightLin A PY PV D := by
    intro z; rw [hD, Matrix.sub_mul, Matrix.mul_sub, hZ z, hZ' z]
  have hDu : D * unitCols (Y := Y) A = 0 := by rw [hD, Matrix.sub_mul, h, sub_self]
  -- `ρ_{e_t}(1 ⊗ y) = c^{-1}(y ⊗ e_t)`
  have hR : ∀ t : Λ, ((1 : Matrix Y Y 𝕜) ⊗ₖ rightMulR A (Pi.single t 1)) * unitColsRight (Y := Y) A =
      Matrix.of fun (p : Y × Λ) (y : Y) => if p.1 = y ∧ p.2 = t then (1 : 𝕜) else 0 := by
    intro t
    ext ⟨y', v⟩ y
    rw [one_kron_mul_apply]
    simp only [rightMulR, unitColsRight, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hy : y' = y
    · simp only [hy, ite_true, true_and]
      have := hlu v t
      rw [← this]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · simp [hy]
  have hcol : ∀ t : Λ, D * PY.cinv * (Matrix.of fun (p : Y × Λ) (y : Y) =>
      if p.1 = y ∧ p.2 = t then (1 : 𝕜) else 0) = 0 := by
    intro t
    have e := hDl (Pi.single t 1)
    have : D * passRightAct A PY (Pi.single t 1) * unitCols (Y := Y) A =
        D * PY.cinv * (Matrix.of fun (p : Y × Λ) (y : Y) =>
          if p.1 = y ∧ p.2 = t then (1 : 𝕜) else 0) := by
      rw [← hR t, passRightAct]
      simp only [Matrix.mul_assoc]
      rw [c_mul_unitCols A PY hU]
    rw [← this, e, Matrix.mul_assoc, hDu, Matrix.mul_zero]
  have hDc : D * PY.cinv = 0 := by
    ext p ⟨y, t⟩
    have := congrFun (congrFun (hcol t) p) y
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at this
    simpa [Matrix.of_apply, ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq] using this
  have : D = 0 := by
    rw [← Matrix.mul_one D, ← PY.cinv_c, ← Matrix.mul_assoc, hDc, Matrix.zero_mul]
  rw [hD] at this
  exact sub_eq_zero.mp this

omit [Fintype Y] in
theorem edgeLeftAct_apply (A : RegAlgebra Λ 𝕜) (x : Λ → 𝕜) (p q : (Λ × Λ) × Y) :
    edgeLeftAct A x p q = if p.1.2 = q.1.2 ∧ p.2 = q.2 then leftMulR A x p.1.1 q.1.1 else 0 := by
  simp only [edgeLeftAct, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases h1 : p.1.2 = q.1.2 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2]

theorem leftExtend_mul_edgeLeftAct (A : RegAlgebra Λ 𝕜) (hA : A.Assoc)
    (X : Matrix (Λ × V) (Λ × Y) 𝕜) (x : Λ → 𝕜) :
    leftExtend A X * edgeLeftAct A x = (leftMulR A x ⊗ₖ (1 : Matrix V V 𝕜)) * leftExtend A X := by
  ext ⟨i, v⟩ ⟨⟨a, b⟩, y⟩
  have lhs : (leftExtend A X * edgeLeftAct A x : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (i, v) ((a, b), y) =
      ∑ a', (∑ t, A.mul i (a', t) * X (t, v) (b, y)) * ∑ s, A.mul a' (s, a) * x s := by
    simp only [Matrix.mul_apply, edgeLeftAct_apply, Fintype.sum_prod_type, mul_ite, mul_zero]
    simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, leftExtend, leftMulR, Matrix.of_apply]
  have rhs : ((leftMulR A x ⊗ₖ (1 : Matrix V V 𝕜)) * leftExtend A X :
      Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (i, v) ((a, b), y) =
      ∑ i', (∑ s, A.mul i (s, i') * x s) * ∑ t, A.mul i' (a, t) * X (t, v) (b, y) := by
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, leftExtend, leftMulR, Matrix.of_apply]
  rw [lhs, rhs]
  have e : ∀ t s, ∑ a', A.mul i (a', t) * A.mul a' (s, a) = ∑ i', A.mul i (s, i') * A.mul i' (a, t) :=
    fun t s => hA i s a t
  have l1 : ∑ a', (∑ t, A.mul i (a', t) * X (t, v) (b, y)) * ∑ s, A.mul a' (s, a) * x s =
      ∑ t, ∑ s, (∑ a', A.mul i (a', t) * A.mul a' (s, a)) * (X (t, v) (b, y) * x s) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    conv_lhs => enter [2, a']; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have r1 : ∑ i', (∑ s, A.mul i (s, i') * x s) * ∑ t, A.mul i' (a, t) * X (t, v) (b, y) =
      ∑ t, ∑ s, (∑ i', A.mul i (s, i') * A.mul i' (a, t)) * (X (t, v) (b, y) * x s) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [l1, r1]
  simp only [e]

theorem edgeRightAct_apply (A : RegAlgebra Λ 𝕜) (PY : RefPassage Λ Y 𝕜) (z : Λ → 𝕜)
    (p q : (Λ × Λ) × Y) :
    edgeRightAct A PY z p q =
      if p.1.1 = q.1.1 then numberedRightAct A PY z (p.1.2, p.2) (q.1.2, q.2) else 0 := rfl

theorem mul_edgeRightAct_apply {P : Type} (A : RegAlgebra Λ 𝕜) (PY : RefPassage Λ Y 𝕜)
    (z : Λ → 𝕜) (M : Matrix P ((Λ × Λ) × Y) 𝕜) (p : P) (a b : Λ) (y : Y) :
    (M * edgeRightAct A PY z : Matrix P ((Λ × Λ) × Y) 𝕜) p ((a, b), y) =
      ∑ q : Λ × Y, M p ((a, q.1), q.2) * numberedRightAct A PY z q (b, y) := by
  simp only [Matrix.mul_apply, edgeRightAct_apply, Fintype.sum_prod_type, mul_ite, mul_zero]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

theorem leftExtend_mul_edgeRightAct (A : RegAlgebra Λ 𝕜) (PY : RefPassage Λ Y 𝕜)
    (X : Matrix (Λ × V) (Λ × Y) 𝕜) (z : Λ → 𝕜) :
    (leftExtend A X * edgeRightAct A PY z : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) =
      leftExtend A (X * numberedRightAct A PY z) := by
  ext ⟨i, v⟩ ⟨⟨a, b⟩, y⟩
  rw [mul_edgeRightAct_apply]
  simp only [leftExtend, Matrix.of_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `leftExtend X` at `((a, b), y)` is `(L_{e_a} ⊗ 1) X` at `(b, y)`. -/
theorem leftExtend_apply_single (A : RegAlgebra Λ 𝕜) (X : Matrix (Λ × V) (Λ × Y) 𝕜)
    (p : Λ × V) (a b : Λ) (y : Y) :
    leftExtend A X p ((a, b), y) =
      ((leftMulR A (Pi.single a 1) ⊗ₖ (1 : Matrix V V 𝕜)) * X) p (b, y) := by
  simp only [leftExtend, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, leftMulR, Pi.single_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem numberedRightAct_mul_leftExtend (A : RegAlgebra Λ 𝕜) (hA : A.Assoc)
    (PV : RefPassage Λ V 𝕜) (hPV : PV.PassLeft A) (X : Matrix (Λ × V) (Λ × Y) 𝕜) (z : Λ → 𝕜) :
    passRightAct A PV z * leftExtend A X = leftExtend A (passRightAct A PV z * X) := by
  ext p ⟨⟨a, b⟩, y⟩
  rw [leftExtend_apply_single, ← Matrix.mul_assoc,
    leftMul_comm_rightAct A hA PV hPV (Pi.single a 1) z, Matrix.mul_assoc]
  simp only [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun q _ => by rw [leftExtend_apply_single, Matrix.mul_apply]

theorem mul_edgeLeftAct_apply {P : Type} (A : RegAlgebra Λ 𝕜) (x : Λ → 𝕜)
    (M : Matrix P ((Λ × Λ) × Y) 𝕜) (p : P) (a b : Λ) (y : Y) :
    (M * edgeLeftAct A x : Matrix P ((Λ × Λ) × Y) 𝕜) p ((a, b), y) =
      ∑ a', M p ((a', b), y) * leftMulR A x a' a := by
  simp only [Matrix.mul_apply, edgeLeftAct_apply, Fintype.sum_prod_type, mul_ite, mul_zero]
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

omit [Fintype Y] [DecidableEq Y] [DecidableEq V] in
theorem atUnit_mul_left {W : Type} [Fintype W] (A : RegAlgebra Λ 𝕜) (M : Matrix (Λ × W) (Λ × V) 𝕜)
    (X : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) : atUnit A (M * X) = M * atUnit A X := by
  ext p ⟨b, y⟩
  simp only [atUnit, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem atUnit_mul_edgeRightAct (A : RegAlgebra Λ 𝕜) (PY : RefPassage Λ Y 𝕜) (z : Λ → 𝕜)
    (X : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) :
    atUnit A (X * edgeRightAct A PY z) = atUnit A X * numberedRightAct A PY z := by
  ext p ⟨b, y⟩
  simp only [atUnit, Matrix.of_apply]
  simp only [mul_edgeRightAct_apply]
  simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, atUnit, Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem mul_edgeUnits (A : RegAlgebra Λ 𝕜) (X : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) :
    X * edgeUnits A = atUnit A X * unitCols A := by
  ext p y
  simp only [Matrix.mul_apply, edgeUnits, unitCols, atUnit, Matrix.of_apply, Fintype.sum_prod_type,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A map commuting with the left action is the left extension of its reading at the unit. -/
theorem eq_leftExtend_atUnit_of_comm (A : RegAlgebra Λ 𝕜)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    {X : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜}
    (hX : ∀ x, X * edgeLeftAct A x = (leftMulR A x ⊗ₖ (1 : Matrix V V 𝕜)) * X) :
    X = leftExtend A (atUnit A X) := by
  ext ⟨i, v⟩ ⟨⟨a, b⟩, y⟩
  have e : ∀ u, (X * edgeLeftAct A (Pi.single a 1) : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (i, v)
      ((u, b), y) = ((leftMulR A (Pi.single a 1) ⊗ₖ (1 : Matrix V V 𝕜)) * X) (i, v) ((u, b), y) :=
    fun u => by rw [hX]
  have lhs : ∑ u, A.unit u * (X * edgeLeftAct A (Pi.single a 1) : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜)
      (i, v) ((u, b), y) = X (i, v) ((a, b), y) := by
    simp only [mul_edgeLeftAct_apply, leftMulR, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h : ∀ a', ∑ u, A.unit u * (X (i, v) ((a', b), y) * A.mul a' (a, u)) =
        (if a' = a then 1 else 0) * X (i, v) ((a', b), y) := by
      intro a'
      rw [← hmu a' a, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have rhs : ∑ u, A.unit u * ((leftMulR A (Pi.single a 1) ⊗ₖ (1 : Matrix V V 𝕜)) * X) (i, v)
      ((u, b), y) = leftExtend A (atUnit A X) (i, v) ((a, b), y) := by
    rw [leftExtend_apply_single, ← atUnit_mul_left]
    rfl
  rw [← lhs, ← rhs]
  exact Finset.sum_congr rfl fun u _ => by rw [e u]

theorem conjugate_mul_unitCols (A : RegAlgebra Λ 𝕜) (PY : RefPassage Λ Y 𝕜)
    (PV : RefPassage Λ V 𝕜) (hUY : PY.PassUnit A) (hUV : PV.PassUnit A) (f : Matrix V Y 𝕜) :
    conjugate PY PV f * unitCols A = unitCols A * f := by
  have h : (f ⊗ₖ (1 : Matrix Λ Λ 𝕜)) * unitColsRight A = unitColsRight A * f := by
    ext ⟨v, s⟩ y
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, unitColsRight,
      Matrix.of_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    ring
  rw [conjugate, Matrix.mul_assoc, c_mul_unitCols A PY hUY, Matrix.mul_assoc, h,
    ← Matrix.mul_assoc, cinv_mul_unitColsRight A PV hUV]

/-- The product law of a passage of the list wire (Lemma 13.19(a)):
`c_Y(x x' ⊗ y) = (1 ⊗ m)(c_Y ⊗ 1)(x ⊗ c_Y(x' ⊗ y))`. -/
def PassageProductLaw (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜) : Prop :=
  ∀ y' v x y x', ∑ t, P.c (y', v) (t, y) * A.mul t (x, x') =
    ∑ y₁, ∑ s, ∑ t, P.c (y₁, s) (x', y) * P.c (y', t) (x, y₁) * A.mul v (t, s)

/-- **Lemma 13.25(a).** The completion `f̂` of `f : Y → V` commutes with the left and the right
action of `𝒩`, satisfies `f̂(1 ⊗ 1 ⊗ y) = 1 ⊗ f(y)`, and is the only map commuting with both
actions that does; if `f` commutes with the passages, `f̂(η ⊗ η' ⊗ y) = η η' ⊗ f(y)`. -/
theorem completion_actions (A : RegAlgebra Λ 𝕜) (hA : A.Assoc)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (PY : RefPassage Λ Y 𝕜) (PV : RefPassage Λ V 𝕜)
    (hPY : PassageProductLaw A PY) (hPV : PassageProductLaw A PV)
    (hUY : PY.PassUnit A) (hUV : PV.PassUnit A) (f : Matrix V Y 𝕜) :
    (∀ x : Λ → 𝕜, completion A PY PV f * edgeLeftAct A x =
        (leftMulR A x ⊗ₖ (1 : Matrix V V 𝕜)) * completion A PY PV f) ∧
    (∀ z : Λ → 𝕜, completion A PY PV f * edgeRightAct A PY z =
        numberedRightAct A PV z * completion A PY PV f) ∧
    completion A PY PV f * edgeUnits A = unitCols A * f ∧
    (∀ X : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜,
        (∀ x : Λ → 𝕜, X * edgeLeftAct A x = (leftMulR A x ⊗ₖ (1 : Matrix V V 𝕜)) * X) →
        (∀ z : Λ → 𝕜, X * edgeRightAct A PY z = numberedRightAct A PV z * X) →
        X * edgeUnits A = unitCols A * f → X = completion A PY PV f) ∧
    (PV.c * ((1 : Matrix Λ Λ 𝕜) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix Λ Λ 𝕜)) * PY.c →
        completion A PY PV f = Matrix.of fun p q => A.mul p.1 q.1 * f p.2 q.2) := by
  have hLY := passLeft_of_passMul A PY hPY
  have hLV := passLeft_of_passMul A PV hPV
  have eY := passRightAct_eq_numbered A hA hmu PY hLY hUY
  have eV := passRightAct_eq_numbered A hA hmu PV hLV hUV
  refine ⟨fun x => ?_, fun z => ?_, ?_, fun X hl hr hu => ?_, fun hf => ?_⟩
  · rw [completion_eq_leftExtend]
    exact leftExtend_mul_edgeLeftAct A hA _ x
  · rw [completion_eq_leftExtend, leftExtend_mul_edgeRightAct, ← eY, ← eV,
      rightLin_conjugate A PY PV f z, numberedRightAct_mul_leftExtend A hA PV hLV]
  · rw [completion_eq_leftExtend, mul_edgeUnits, atUnit_leftExtend,
      conjugate_mul_unitCols A PY PV hUY hUV]
  · rw [eq_leftExtend_atUnit_of_comm A hmu hl, completion_eq_leftExtend]
    congr 1
    refine rightLin_eq_of_unitCols A A.unit_mul PY PV hUY (fun z => ?_)
      (rightLin_conjugate A PY PV f) ?_
    · rw [eY, eV, ← atUnit_mul_edgeRightAct, hr z, atUnit_mul_left]
    · rw [← mul_edgeUnits, hu, conjugate_mul_unitCols A PY PV hUY hUV]
  · have hc : conjugate PY PV f = (1 : Matrix Λ Λ 𝕜) ⊗ₖ f := by
      rw [conjugate, Matrix.mul_assoc, ← hf, ← Matrix.mul_assoc, PV.cinv_c, Matrix.one_mul]
    rw [completion_eq_leftExtend, hc]
    ext ⟨i, v⟩ ⟨⟨a, b⟩, y⟩
    simp only [leftExtend, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
      one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end SymPlGH.Paper
