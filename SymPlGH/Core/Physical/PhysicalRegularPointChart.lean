module

public import SymPlGH.Core.Physical.PhysicalRegularPointReadout

/-!
# Point coefficients of the regular opening

The copy of the regular unit in a numbered slot has precisely
the coefficients of that physical slot map. A reader's matrix
can thus be evaluated in the same chart as the regular points.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Equiv
open scoped Classical Kronecker

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R) (flip : SatisfiesCopyUnitFlip R)

local notation "q" => (n + 2)
local notation "H" => (Fin (n + 2) → C)
local notation "H₁" => (Fin 1 → C)
local notation "W" => (Fin (n + 3) → C)
local notation "I" => (1 : Matrix H H ℂ)
local notation "P" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "m" => physicalRegularProduct (n := n) R square braid self fix natural
local notation "η" => physicalRegularProductUnit (n := n) R square braid self fix natural
local notation "γ" => physicalRegularSlotMap (n := n) R square braid self fix natural
local notation "z" => physicalRegularSlotPoint (n := n) R square braid self fix natural
local notation "U" => physicalRegularSlotCopy (n := n) R square braid self fix natural
local notation "T" => physicalCableBlockExchange (n := n) R square braid
local notation "v" => (Fin.appendEquiv (n + 2) 1 : H × H₁ ≃ W)

omit [Fintype C] in
private theorem appendCodePointMatrix_basis_apply (a : H₁) (w : W) (x : H) :
    (appendCodePointMatrix (oneWireBasisPoint a) : Matrix W H ℂ) w x =
      if w = v (x, a) then 1 else 0 := by
  obtain ⟨⟨y, b⟩, rfl⟩ := (Equiv.surjective v) w
  unfold appendCodePointMatrix
  rw [Matrix.submatrix_apply, Equiv.symm_apply_apply]
  change I y x * (if b = a then 1 else 0) = _
  have eq : v (y, b) = v (x, a) ↔ y = x ∧ b = a := by
    rw [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  rw [Matrix.one_apply]
  by_cases same : y = x <;> by_cases code : b = a <;> simp [eq, same, code]

include flip in
/-- Each row of the slot map is read from the corresponding
physical copy of the regular unit, with no basis change on the
one-wire coordinates. -/
theorem physicalRegularSlotChart_unitCoefficients (i : Fin q) (x : H) (a : H₁) :
    (U i * η) (v (x, a)) () = γ i x a := by
  let p := oneWireBasisPoint a
  let E : Matrix W H ℂ := appendCodePointMatrix p
  have read := congrArg (fun M : Matrix H Unit ℂ => M x ())
    (physicalRegularSlotPoint_unitRead R square braid self fix natural flip p
      (oneWireBasisPoint_copyPoint a) i)
  change ((Eᴴ * U i) * η) x () = (γ i * p) x () at read
  rw [Matrix.mul_assoc] at read
  rw [Matrix.mul_apply] at read
  have evalE (w : W) : Eᴴ x w = if w = v (x, a) then 1 else 0 := by
    rw [Matrix.conjTranspose_apply]
    change star ((appendCodePointMatrix (oneWireBasisPoint a) : Matrix W H ℂ) w x) = _
    rw [appendCodePointMatrix_basis_apply]
    by_cases eq : w = v (x, a) <;> simp [eq]
  simp only [evalE, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at read
  have basis : (γ i * p) x () = γ i x a := by
    simp [Matrix.mul_apply, p, oneWireBasisPoint, mul_ite]
  exact read.trans basis

end SymPlGH.CopyPartition
