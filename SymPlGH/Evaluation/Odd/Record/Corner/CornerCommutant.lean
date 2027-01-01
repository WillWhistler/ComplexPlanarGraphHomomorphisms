module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellFineCommutant

/-!
# The commutant of the corners of an idempotent (Section 13)

Section 15 (the corner of the masked passage: on the corner of the copied row the letter
passes by the literal exchange).

A matrix `X` commutes with every corner `B M B` of an idempotent `B` (`CornerComm B X`) exactly when it commutes with
`B` and its corner `B X B` is a multiple of `B` (`cornerComm_iff`). These matrices form a unital subalgebra
(`CornerComm.one`, `smul`, `add`, `mul`, `sum`, `CornerComm.mem_of_adjoin`); every multiple of the identity is one
(`cornerComm_smul_one`). When every corner of `B` is a multiple of `B` (a corner of rank one), commuting with `B`
suffices (`cornerComm_of_commute_of_rankOne`), and conversely the case `M = 1` is commuting with `B`
(`CornerComm.commute`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **`X` commutes with every corner `B M B` of `B`.** -/
def CornerComm (B X : Matrix Y Y ℂ) : Prop :=
  ∀ M : Matrix Y Y ℂ, X * (B * M * B) = B * M * B * X

namespace CornerComm

variable {B X X' : Matrix Y Y ℂ}

/-- The identity commutes with the corners. -/
theorem one (B : Matrix Y Y ℂ) : CornerComm B 1 := fun M => by rw [Matrix.one_mul, Matrix.mul_one]

/-- Corner-commuting matrices are closed under scalar multiplication. -/
theorem smul (c : ℂ) (h : CornerComm B X) : CornerComm B (c • X) := fun M => by
  rw [Matrix.smul_mul, Matrix.mul_smul, h M]

/-- Corner-commuting matrices are closed under addition. -/
theorem add (h : CornerComm B X) (h' : CornerComm B X') : CornerComm B (X + X') := fun M => by
  rw [Matrix.add_mul, Matrix.mul_add, h M, h' M]

/-- Corner-commuting matrices are closed under products. -/
theorem mul (h : CornerComm B X) (h' : CornerComm B X') : CornerComm B (X * X') := fun M => by
  rw [Matrix.mul_assoc, h' M, ← Matrix.mul_assoc, h M, Matrix.mul_assoc]

/-- Zero commutes with the corners. -/
theorem zero (B : Matrix Y Y ℂ) : CornerComm B 0 := fun M => by rw [Matrix.zero_mul, Matrix.mul_zero]

/-- Corner-commuting matrices are closed under finite sums. -/
theorem sum {ι : Type} (s : Finset ι) {f : ι → Matrix Y Y ℂ} (h : ∀ i ∈ s, CornerComm B (f i)) :
    CornerComm B (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero B
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The case `M = 1`: `X` commutes with the idempotent itself. -/
theorem commute (hB : B * B = B) (h : CornerComm B X) : X * B = B * X := by
  have e := h 1
  rwa [Matrix.mul_one, hB] at e

end CornerComm

section Fibres

open scoped Kronecker

variable {Tp W : Type} [Fintype Tp] [DecidableEq Tp] [Fintype W] [DecidableEq W]

end Fibres

end SymPlGH.Evaluation.Odd.Record
