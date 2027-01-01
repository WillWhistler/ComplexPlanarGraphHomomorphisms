module

public import SymPlGH.Paper.Section15StepsHostCommBase

/-!
# Evaluation at one slot of the list algebra

A left action on the unit column can be expressed by the right actions
at the same slot and the blocks of its passage. For a right-linear map,
this gives a formula involving only its columns on the unit.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps.Corner

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

private def slotInsert {N : Type} (v : N → ℂ) (Y : Type) [DecidableEq Y] :
    Matrix (N × Y) Y ℂ := Matrix.of fun i y => if i.2 = y then v i.1 else 0

private theorem kron_slotInsert {N Y : Type} [Fintype N] [Fintype Y] [DecidableEq Y]
    (A : Matrix N N ℂ) (B : Matrix Y Y ℂ) (v : N → ℂ) :
    (A ⊗ₖ B) * slotInsert v Y = slotInsert (A *ᵥ v) Y * B := by
  ext ⟨i,x⟩ y
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, slotInsert, Matrix.of_apply,
    Matrix.kroneckerMap_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

variable {F : CodeFamily Bool} {k : ℕ} (sort : Fin k → Bool) {Y : Type} [Fintype Y] [DecidableEq Y]
  (P : F.Carrier Y)

private theorem slotInsert_left (v : F.Tup sort → ℂ) :
    listLeft F sort v *ᵥ F.frameUnit sort = v := by
  funext n
  simp only [Matrix.mulVec, dotProduct, listLeft, leftMulM, Matrix.of_apply, frameUnit, mul_one]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, F.frame_mul_unit sort, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem slotInsert_right (v : F.Tup sort → ℂ) :
    rightMulM (F.frameMul sort) v *ᵥ F.frameUnit sort = v := by
  funext n
  simp only [Matrix.mulVec, dotProduct, rightMulM, Matrix.of_apply, frameUnit, mul_one]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, F.frame_unit_mul sort, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem slot_block_resolution (s : Bool) (c a : F.X s) :
    ∑ b, (passageBlock (P.pass s) b c)ᴴ * passageBlock (P.pass s) b a =
      if c = a then 1 else 0 := by
  ext x y
  have h := congrFun₂ (P.magic s).unitary.1 (c,x) (a,y)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply] at h
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, passageBlock]
  rw [Finset.sum_comm, h]
  by_cases hc : c = a <;> simp [Matrix.one_apply, hc]

private theorem slotInsert_expand (r : Fin k) (a : F.X (sort r)) :
    adjLeft (Y := Y) F sort (placeOne F sort r a) * slotInsert (F.frameUnit sort) Y =
      ∑ b, adjRight F sort P (placeOne F sort r b) * slotInsert (F.frameUnit sort) Y *
        passageBlock (P.pass (sort r)) b a := by
  rw [adjLeft, kron_slotInsert _ (1 : Matrix Y Y ℂ), Matrix.mul_one, slotInsert_left]
  simp only [placeOne, listGamma, adjRight, FrameChain.rightActM_slotPoint,
    Matrix.sum_mul, kron_slotInsert, slotInsert_right, Matrix.mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Matrix.mul_sum, slot_block_resolution]
  rw [Finset.sum_eq_single a]
  · rw [ite_eq_left rfl, Matrix.mul_one]
  · intro b _ h
    rw [ite_eq_right h, Matrix.mul_zero]
  · simp

private theorem slotInsert_columns (X : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ)
    (n : F.Tup sort) (x y : Y) :
    listColumns F sort X (n,x,y) = (X * slotInsert (F.frameUnit sort) Y) (n,x) y := by
  simp only [listColumns, Matrix.mul_apply, Fintype.sum_prod_type, slotInsert, Matrix.of_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A right-linear operator evaluated after left multiplication at a slot
is obtained from its unit columns by the right actions and passage blocks. -/
theorem listColumns_mul_adjLeft_placeOne
    {X : Matrix (F.Tup sort × Y) (F.Tup sort × Y) ℂ} (hX : ListRightLinear sort P X)
    (r : Fin k) (a : F.X (sort r)) (n : F.Tup sort) (x y : Y) :
    listColumns F sort (X * adjLeft (Y := Y) F sort (placeOne F sort r a)) (n,x,y) =
      ∑ b, ∑ z, passageBlock (P.pass (sort r)) b a z y *
        (adjRight F sort P (placeOne F sort r b) *ᵥ
          (fun t => listColumns F sort X (t.1,t.2,z))) (n,x) := by
  rw [slotInsert_columns, Matrix.mul_assoc, slotInsert_expand sort P r a, Matrix.mul_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hX _, Matrix.mul_assoc _ X, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mul_comm]
  simp only [slotInsert_columns]
  rfl

end SymPlGH.Paper.Section15Steps.Corner
