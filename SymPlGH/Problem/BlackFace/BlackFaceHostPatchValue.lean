module

public import SymPlGH.Problem.BlackFace.BlackFaceHostPatch
public import SymPlGH.Core.LabelledCycleMatrixProduct
public import Mathlib.Data.Matrix.Basis

/-!
# Matrix-unit values of the ordered host patch

The carrier stores the row and column of a matrix unit. The
ternary product has its output first. Every internal strand
contracts one matrix-unit index in that chosen carrier basis.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open Matrix SymPlGH SymPlGH.Diagram SymPlGH.Diagram.OrderedGadget
open scoped BigOperators

variable {K C : Type} [Field K] [Fintype C] [DecidableEq C] {d : ℕ}

omit [Fintype C] in
/-- Matrix unit in the coordinate pair stored on one host strand. -/
def hostMatrixUnit (index : Domain d ≃ C × C) (x : Domain d) : Matrix C C K :=
  Matrix.single (index x).1 (index x).2 1

/-- Output component of the product of two host units. -/
def hostProductTensor (index : Domain d ≃ C × C) (pins : Fin 3 → Domain d) : K :=
  let M : Matrix C C K := hostMatrixUnit index (pins 1) * hostMatrixUnit index (pins 2)
  M (index (pins 0)).1 (index (pins 0)).2

/-- Scalar trace coupon on the same matrix-unit chart. -/
def hostTraceTensor (index : Domain d ≃ C × C) (pins : Fin 1 → Domain d) : K :=
  Matrix.trace (hostMatrixUnit index (pins 0))

/-- Summing the entries of `A` times the host matrix units over the domain gives `A`. -/
theorem hostMatrixUnit_expansion (index : Domain d ≃ C × C) (A : Matrix C C K) :
    (∑ x : Domain d, A (index x).1 (index x).2 • hostMatrixUnit index x) = A := by
  calc
    _ = ∑ p : C × C, A p.1 p.2 • (Matrix.single p.1 p.2 1 : Matrix C C K) := by
      apply Fintype.sum_equiv index
      intro x
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Matrix.smul_single,smul_eq_mul,mul_one]
      exact (Matrix.matrix_eq_sum_single A).symm

/-- The open host patch has exactly the coefficient of the
ordered product in the advertised output matrix-unit slot. -/
theorem blackFaceOpenHostPatch_matrixUnit_value (index : Domain d ≃ C × C) (n : ℕ)
    (out : Domain d) (word : Fin (n+1) → Domain d) :
    (blackFaceOpenHostPatch (hostProductTensor (K := K) index) n).evaluate (Fin.cons out word) =
      (labelledPathProduct n (fun i => hostMatrixUnit index (word i))) (index out).1 (index out).2 := by
  induction n generalizing out with
  | zero =>
    rw [blackFaceOpenHostPatch,evaluate_strand,labelledPathProduct]
    have equality : out = word 0 ↔
        (index (word 0)).1 = (index out).1 ∧ (index (word 0)).2 = (index out).2 :=
      ⟨fun same => by rw [same]; exact ⟨rfl,rfl⟩,fun same => (index.injective (Prod.ext same.1 same.2)).symm⟩
    rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl,Fin.cons_zero,Fin.cons_succ]
    simp only [hostMatrixUnit,Matrix.single,Matrix.of_apply,equality]
  | succ n ih =>
    let tail (i : Fin (n+1)) := word i.succ
    have split : word = Fin.cons (word 0) tail := (Fin.cons_self_tail word).symm
    conv_lhs => rw [split]
    rw [blackFaceOpenHostPatch_value_succ,labelledPathProduct]
    simp_rw [ih,hostProductTensor,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
    let A : Matrix C C K := hostMatrixUnit index (word 0)
    let B : Matrix C C K := labelledPathProduct n (fun i => hostMatrixUnit index (tail i))
    have expanded := congrArg (fun T : Matrix C C K => (A * T) (index out).1 (index out).2)
      (hostMatrixUnit_expansion index B)
    simp only [Matrix.mul_sum,Matrix.mul_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at expanded
    change (∑ x : Domain d, ((A * hostMatrixUnit index x) : Matrix C C K) (index out).1 (index out).2 *
      B (index x).1 (index x).2) = (A * B) (index out).1 (index out).2
    rw [← expanded]
    apply Finset.sum_congr rfl
    intro x _
    exact mul_comm _ _

/-- Closing the physical ordered patch traces its ordered
matrix-unit product, with its original boundary order. -/
theorem blackFaceClosedHostPatch_matrixUnit_value (index : Domain d ≃ C × C) (n : ℕ)
    (word : Fin (n+1) → Domain d) :
    (blackFaceClosedHostPatch (hostProductTensor (K := K) index) (hostTraceTensor index) n).evaluate word =
      Matrix.trace (labelledPathProduct n (fun i => hostMatrixUnit index (word i))) := by
  rw [blackFaceClosedHostPatch_value]
  simp_rw [blackFaceOpenHostPatch_matrixUnit_value,hostTraceTensor]
  let A : Matrix C C K := labelledPathProduct n (fun i => hostMatrixUnit index (word i))
  have expanded := congrArg Matrix.trace (hostMatrixUnit_expansion index A)
  simp only [Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul] at expanded
  change (∑ x, (hostMatrixUnit (K := K) index x).trace * A (index x).1 (index x).2) = A.trace
  rw [← expanded]
  apply Finset.sum_congr rfl
  intro x _
  exact mul_comm _ _

end SymPlGH.Record
