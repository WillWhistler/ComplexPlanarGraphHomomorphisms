module

public import SymPlGH.Paper.Section15StepsListFrobenius
public import SymPlGH.Paper.Section15StepsStrings

/-!
# The multiplications of the list algebra and their traces (head of Part D, *Lists and numberings*)

The list algebra `𝒩` of a list with numbers of the sorts `sort` is the frame of the code family on
these slots, a special dagger Frobenius algebra (`list_specialDaggerFrobenius`). Its left and right
multiplications are the left and right actions of the columns of its elements, and the right
multiplication by `k` has the trace of the left one.

* `listCol`: a function on the tuples as a column.
* `listLeft_eq`, `listRight_eq`: the left and the right multiplications of `𝒩` as the actions of
  the column of the element.
* `trace_listRight`: **`Tr R_k = Tr L_k = τ(k)`** on `𝒩`, for lists of at least two numbers.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

section ListTraces

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- The column of a function on the tuples. -/
abbrev listCol {N : ℕ} {sort : Fin N → σ} (η : F.Tup sort → ℂ) : Matrix (F.Tup sort) Unit ℂ :=
  Matrix.of fun z _ => η z

/-- **The left multiplication of the list algebra is the left action of the column.** -/
theorem listLeft_eq {N : ℕ} (sort : Fin N → σ) (η : F.Tup sort → ℂ) :
    listLeft F sort η = frobeniusLeftAction (F.frameMul sort) (listCol F η) := by
  ext i j
  rw [frobeniusLeftAction_apply]
  simp [listLeft, leftMulM]

/-- **The right multiplication of the list algebra is the right action of the column.** -/
theorem listRight_eq {N : ℕ} (sort : Fin N → σ) (η : F.Tup sort → ℂ) :
    listRight F sort η = frobeniusRightAction (F.frameMul sort) (listCol F η) := by
  ext i j
  rw [frobeniusRightAction_apply]
  simp [listRight, rightMulM]

/-- **`Tr R_k = Tr L_k`** on the list algebra: both are `τ(k)`. -/
theorem trace_listRight {n : ℕ} (sort : Fin (n + 2) → σ) (k : F.Tup sort → ℂ) :
    (listRight F sort k).trace = (listLeft F sort k).trace := by
  rw [listRight_eq, listLeft_eq]
  exact trace_rightAction (list_specialDaggerFrobenius F sort) _

end ListTraces

end SymPlGH.Paper.Section15Steps
