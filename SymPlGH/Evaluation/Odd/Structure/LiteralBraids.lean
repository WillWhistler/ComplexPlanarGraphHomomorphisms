module

public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import SymPlGH.Core.ProbeHalfBraidRestriction
public import SymPlGH.Core.HadamardClassIncidencePassage
public import SymPlGH.Core.FiveRailExchangeLaws

/-!
# The literal exchange of two codes in a code family (Section 15)

Theorem 15.11 and Section 13 (the laws of the crossings of a code family).

The literal exchange `ℓ = coordinateCodeExchange` has the blocks `ℓ_{e i} = [e = i] I`. It is unitary,
magic, flips both units, its adjoint is the literal exchange in the other order, and every half-braid
in which two of the three passages are literal holds for any third passage; a half-braid whose
exchange is literal is equivalent to the commutation of the blocks of the other two passages.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

omit [Fintype A] [Fintype B] in
/-- The block of the literal exchange at `(e, i)` is `1` when `e = i`, and `0` otherwise. -/
theorem literal_block (e i : A) :
    passageBlock (coordinateCodeExchange (D := A) (X := B)) e i = if e = i then 1 else 0 :=
  coordinateCodeExchange_block e i

omit [Fintype A] [Fintype B] in
/-- The adjoint of the literal exchange is the reversed literal exchange. -/
theorem literal_adjoint :
    (coordinateCodeExchange (D := A) (X := B))ᴴ = coordinateCodeExchange (D := B) (X := A) := by
  ext ⟨a, b⟩ ⟨b', a'⟩
  simp [coordinateCodeExchange, Matrix.conjTranspose_apply, Matrix.one_apply, and_comm, eq_comm]

/-- The literal exchange is unitary. -/
theorem literal_unitary :
    (coordinateCodeExchange (D := A) (X := B))ᴴ * coordinateCodeExchange (D := A) (X := B) = 1 ∧
      coordinateCodeExchange (D := A) (X := B) * (coordinateCodeExchange (D := A) (X := B))ᴴ = 1 := by
  constructor <;>
  · ext ⟨x, y⟩ ⟨x', y'⟩
    simp [coordinateCodeExchange, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Prod.ext_iff, ite_and]
    try (split_ifs <;> simp_all)

/-- The literal exchange has checkerboard block projections. -/
theorem literal_magic : CheckerboardBlockProjections (coordinateCodeExchange (D := A) (X := B)) := by
  refine ⟨fun a x => ?_, fun a x z => ?_, fun x a c => ?_, fun a => ?_, fun x => ?_⟩
  · rw [literal_block]
    split_ifs
    · exact Matrix.isHermitian_one
    · exact Matrix.isHermitian_zero
  · simp only [literal_block]
    split_ifs <;> simp_all
  · simp only [literal_block]
    split_ifs <;> simp_all
  · simp [literal_block]
  · simp [literal_block]

omit [Fintype A] in
/-- The blocks of the literal exchange fix the all-ones vector diagonally. -/
theorem literal_unitFlip (a b : A) :
    passageBlock (coordinateCodeExchange (D := A) (X := B)) a b *ᵥ (fun _ : B => (1 : ℂ)) =
      if a = b then (fun _ : B => (1 : ℂ)) else 0 := by
  rw [literal_block]
  split_ifs <;> simp

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A half-braid with literal second and third passages holds for every first one. -/
theorem probeHalfBraid_self_literal_literal (C : Matrix (B × A) (A × B) ℂ) :
    ProbeHalfBraid C (coordinateCodeExchange (D := A) (X := X)) (coordinateCodeExchange (D := B) (X := X)) := by
  intro p u q v
  simp only [literal_block, Fintype.sum_prod_type, mul_ite, ite_mul, one_mul, zero_mul, mul_one,
    mul_zero, smul_ite, smul_zero]
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']

omit [DecidableEq X] in
/-- Commuting blocks give the half-braid with the literal exchange. -/
theorem probeHalfBraid_literal_of_commute {R : Matrix (X × A) (A × X) ℂ} {S : Matrix (X × B) (B × X) ℂ}
    (comm : ∀ a c b d, passageBlock R a c * passageBlock S b d = passageBlock S b d * passageBlock R a c) :
    ProbeHalfBraid (coordinateCodeExchange (D := A) (X := B)) R S := by
  intro p u q v
  simp only [coordinateCodeExchange, Matrix.submatrix_apply, Matrix.one_apply, Equiv.prodComm_apply,
    Prod.swap_prod_mk, id, Fintype.sum_prod_type, Prod.mk.injEq, ite_smul, one_smul, zero_smul]
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', comm]

/-- A half-braid with literal exchange and literal third passage holds for every second one. -/
theorem probeHalfBraid_literal_self_literal (R : Matrix (X × A) (A × X) ℂ) :
    ProbeHalfBraid (coordinateCodeExchange (D := A) (X := B)) R (coordinateCodeExchange (D := B) (X := X)) :=
  probeHalfBraid_literal_of_commute fun a c b d => by
    rw [literal_block]
    split_ifs <;> simp

/-- A half-braid with literal exchange and literal second passage holds for every third one. -/
theorem probeHalfBraid_literal_literal_self (S : Matrix (X × B) (B × X) ℂ) :
    ProbeHalfBraid (coordinateCodeExchange (D := A) (X := B)) (coordinateCodeExchange (D := A) (X := X)) S :=
  probeHalfBraid_literal_of_commute fun a c b d => by
    rw [literal_block]
    split_ifs <;> simp

end SymPlGH.CopyPartition
