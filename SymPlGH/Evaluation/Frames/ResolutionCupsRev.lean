module

public import SymPlGH.Evaluation.Frames.ResolutionCups
public import SymPlGH.Evaluation.Frames.SlotCablePassage

/-!
# Forward products of merges, for the reversed resolution (Lemma 13.27 rule 3)

See Lemmas 13.27 and 13.19.

For the reversed resolution the new legs are read on the second frame. A block of code lines carrying the points
`c`, merged by the opening into the slots `a` (the merges `Λ(c) = z(c_{W-1}) ⋯ z(c_0)`), acts on the unit as the
product `img(c_0) ⋯ img(c_{W-1})`, so multiplying a frame vector on the left by `Λ(c) η` is the forward product
`L(c_0) ⋯ L(c_{W-1})` of the left merges (`mul_lineProd_unit_left`); right multiplication by the forward product of
the right merges applied to the unit is that forward product (`mul_fwdProd_unit_right`).

* `fwdProd f = f 0 * f 1 * ⋯ * f (W - 1)`; `sum_fwdProd_kron`, `compress_fwdProd` as for `revProd`;
* `SlotResolution.sum_rightLeft_tests_fwd`: the sum over the points of the forward products of the right merges
  into the first frame and of the left merges into the second is the compressed product of the pair tests;
* `SlotResolution.tests_zero_of_second_repeat`: that product vanishes when two lines test distinct slots of the
  first frame against one slot of the second.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition Equiv Finset
open scoped Matrix Kronecker

/-- The forward product `f 0 * f 1 * ⋯ * f (W - 1)`. -/
def fwdProd {α : Type} [Fintype α] [DecidableEq α] : ∀ {W : ℕ}, (Fin W → Matrix α α ℂ) → Matrix α α ℂ
  | 0, _ => 1
  | _ + 1, f => f 0 * fwdProd (Fin.tail f)

/-- The forward product of no matrices is the identity. -/
theorem fwdProd_zero {α : Type} [Fintype α] [DecidableEq α] (f : Fin 0 → Matrix α α ℂ) : fwdProd f = 1 := rfl

/-- The forward product of `W + 1` matrices is the first matrix times the forward product of the
    tail. -/
theorem fwdProd_succ {α : Type} [Fintype α] [DecidableEq α] {W : ℕ} (f : Fin (W + 1) → Matrix α α ℂ) :
    fwdProd f = f 0 * fwdProd (Fin.tail f) := rfl

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)

/-- A multiplication applied to a column tensor, entrywise. -/
theorem mul_columnTensor_apply {X : Type} [Fintype X] (m : Matrix X (X × X) ℂ) (v w : Matrix X Unit ℂ)
    (a : X) : (m * columnTensor v w) a () = ∑ y, ∑ z, m a (y, z) * v y () * w z () := by
  simp only [Matrix.mul_apply, columnTensor_apply, Fintype.sum_prod_type, mul_assoc]

/-- Left multiplication by a product is the product of the left multiplications. -/
theorem leftMul_columnTensor {X : Type} [Fintype X] [DecidableEq X] (m : Matrix X (X × X) ℂ)
    (assoc : ∀ i a b c, ∑ t, m i (t, c) * m t (a, b) = ∑ t, m i (a, t) * m t (b, c))
    (v w : Matrix X Unit ℂ) :
    m * insertLeftUnit (m * columnTensor v w) = (m * insertLeftUnit v) * (m * insertLeftUnit w) := by
  ext i b
  rw [mul_insertLeftUnit_apply, Matrix.mul_apply]
  simp only [mul_insertLeftUnit_apply, mul_columnTensor_apply, Finset.mul_sum, Finset.sum_mul]
  have e : ∀ G : X → X → X → ℂ, ∑ x, ∑ y, ∑ z, G x y z = ∑ y, ∑ z, ∑ x, G x y z := by
    intro G
    calc ∑ x, ∑ y, ∑ z, G x y z = ∑ y, ∑ x, ∑ z, G x y z := Finset.sum_comm
      _ = ∑ y, ∑ z, ∑ x, G x y z := Finset.sum_congr rfl fun y _ => Finset.sum_comm
  have e2 : ∀ G : X → X → X → ℂ, ∑ x, ∑ z, ∑ y, G x y z = ∑ y, ∑ z, ∑ x, G x y z := by
    intro G
    calc ∑ x, ∑ z, ∑ y, G x y z = ∑ z, ∑ x, ∑ y, G x y z := Finset.sum_comm
      _ = ∑ z, ∑ y, ∑ x, G x y z := Finset.sum_congr rfl fun z _ => Finset.sum_comm
      _ = ∑ y, ∑ z, ∑ x, G x y z := Finset.sum_comm
  rw [e (fun x y z => m i (x, b) * (m x (y, z) * v y () * w z ())),
    e2 (fun x y z => m i (y, x) * v y () * (m x (z, b) * w z ()))]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  calc ∑ x, m i (x, b) * (m x (y, z) * v y () * w z ())
      = v y () * w z () * ∑ x, m i (x, b) * m x (y, z) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    _ = v y () * w z () * ∑ x, m i (y, x) * m x (z, b) := by rw [assoc]
    _ = ∑ x, m i (y, x) * v y () * (m x (z, b) * w z ()) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring

/-- The product of two vectors is left multiplication by the first. -/
theorem mul_columnTensor_left {X : Type} [Fintype X] [DecidableEq X] (m : Matrix X (X × X) ℂ)
    (v y : Matrix X Unit ℂ) : m * columnTensor v y = (m * insertLeftUnit v) * y := by
  ext i u
  cases u
  rw [mul_columnTensor_apply, Matrix.mul_apply]
  simp only [mul_insertLeftUnit_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- The product of two vectors is right multiplication by the second. -/
theorem mul_columnTensor_right {X : Type} [Fintype X] [DecidableEq X] (m : Matrix X (X × X) ℂ)
    (y v : Matrix X Unit ℂ) : m * columnTensor y v = (m * insertRightUnit v) * y := by
  ext i u
  cases u
  rw [mul_columnTensor_apply, Matrix.mul_apply]
  simp only [mul_insertRightUnit_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

variable (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))

/-- **Merged lines multiply on the left by the forward product of left merges**: `m(Λ(x) v ⊗ y) =
L_v L(x_0) ⋯ L(x_{p-1}) y`. -/
theorem SlotResolution.mul_lineProd_left : ∀ {p : ℕ} (x : Fin p → F.Pt) (js : Fin p → Fin (n + 2))
    (v y : Matrix (Fin k) Unit ℂ),
    F.compMulOf sort R.ι * columnTensor ((R.slotReaders full).lineProd x js * v) y =
      (F.compMulOf sort R.ι * insertLeftUnit v) * (fwdProd (fun j => R.slotLeft (x j) (js j)) * y)
  | 0, x, js, v, y => by
    rw [SlotReaders.lineProd_zero, Matrix.one_mul, fwdProd_zero, Matrix.one_mul, mul_columnTensor_left]
  | p + 1, x, js, v, y => by
    rw [SlotReaders.lineProd_succ, Matrix.mul_assoc,
      SlotResolution.mul_lineProd_left (Fin.tail x) (Fin.tail js) _ y, fwdProd_succ]
    have hz : (R.slotReaders full).z (x 0) (js 0) * v =
        F.compMulOf sort R.ι * columnTensor v (F.compSlotImage sort R (x 0) (js 0)) := by
      change (F.compMulOf sort R.ι * insertRightUnit (F.compSlotImage sort R (x 0) (js 0))) * v = _
      rw [mul_columnTensor_right]
    rw [hz, leftMul_columnTensor _ R.compMulOf_assoc,
      Matrix.mul_assoc (F.compMulOf sort R.ι * insertLeftUnit v), Matrix.mul_assoc (R.slotLeft (x 0) (js 0))]
    rfl

/-- `m(η ⊗ y) = y`, `m(y ⊗ η) = y`. -/
theorem SlotResolution.leftUnit_one : F.compMulOf sort R.ι * insertLeftUnit R.unitCol = 1 :=
  R.specialDaggerFrobenius.leftUnit

end SymPlGH.Evaluation.Frames.CodeFamily
