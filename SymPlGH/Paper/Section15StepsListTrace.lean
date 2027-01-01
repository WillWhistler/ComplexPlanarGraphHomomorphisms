module

public import SymPlGH.Paper.Section15StepsListStar
public import SymPlGH.Paper.Section15StepsLiftsTraces

/-!
# Section 15.11: the counit of the list algebra is a trace

The list algebra `𝒩 = (F.Tup sort, F.frameMul sort, F.frameUnit sort)` with its counit `ε(z) = ∑_k z_k`:

* `listLeft_trace`: `tr L_η = ε(η)`;
* `frameMul_counit_comm`: `ε(e_s e_t) = ε(e_t e_s)`, the counit is tracial;
* `listRight_adj_of_listLeft_adj`: **if `(L_η)^* = L_{η'}` then `(R_η)^* = R_{η'}`**: one star for both
  multiplications.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder
open SymPlGH.Evaluation.Odd.Opened (cableBlocks)

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

variable {N : ℕ} (sort : Fin N → σ)

/-- **The trace of a left multiplication is the counit**: `tr L_η = ∑_a η_a`. -/
theorem listLeft_trace (η : F.Tup sort → ℂ) : (listLeft F sort η).trace = ∑ a, η a := by
  simp only [Matrix.trace, Matrix.diag, listLeft, leftMulM, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_mul, frameMul_diag_sum, one_mul]

/-- **The counit of the list algebra is tracial**: `ε(e_s e_t) = ε(e_t e_s)`. -/
theorem frameMul_counit_comm (s t : F.Tup sort) :
    ∑ k, F.frameMul sort k (s, t) = ∑ k, F.frameMul sort k (t, s) := by
  have hp : ∀ a b : F.Tup sort, ∑ k, F.frameMul sort k (a, b) =
      (listLeft F sort (F.frameProd sort (Pi.single a 1) (Pi.single b 1))).trace := by
    intro a b
    rw [listLeft_trace]
    simp only [CodeFamily.frameProd, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  rw [hp, hp, listLeft_mul, listLeft_mul, Matrix.trace_mul_comm]

/-- **One star for both multiplications**: if `(L_η)^* = L_{η'}` then `(R_η)^* = R_{η'}`. -/
theorem listRight_adj_of_listLeft_adj (η η' : F.Tup sort → ℂ) (h : (listLeft F sort η)ᴴ = listLeft F sort η') :
    (listRight F sort η)ᴴ = listRight F sort η' := by
  obtain ⟨η'', h''⟩ := listRight_star F sort η
  have hl : ∀ t, η' t = ∑ k, star (listLeft F sort η k t) := by
    intro t
    have e := congrFun (congrArg (fun A => A *ᵥ F.frameUnit sort) h) t
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, CodeFamily.frameUnit, mul_one] at e
    rw [e]
    simp only [listLeft, leftMulM, Matrix.of_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, CodeFamily.frame_mul_unit, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have hr : ∀ t, η'' t = ∑ k, star (listRight F sort η k t) := by
    intro t
    have e := congrFun (congrArg (fun A => A *ᵥ F.frameUnit sort) h'') t
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, CodeFamily.frameUnit, mul_one] at e
    rw [e]
    simp only [listRight, rightMulM, Matrix.of_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, CodeFamily.frame_unit_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have heq : η' = η'' := by
    funext t
    rw [hl, hr, ← star_sum, ← star_sum]
    congr 1
    simp only [listLeft, listRight, leftMulM, rightMulM, Matrix.of_apply]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun k s => F.frameMul sort k (t, s) * η s)]
    simp only [← Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by rw [frameMul_counit_comm]
  rw [h'', heq]

end SymPlGH.Paper.Section15Steps
