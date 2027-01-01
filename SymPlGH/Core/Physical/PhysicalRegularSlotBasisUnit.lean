module

public import SymPlGH.Core.Physical.PhysicalRegularCarrierPointProjection

/-!
# The unit in one regular slot

The slot chart reads the ordinary COPY unit by summing over
the appended code index. That contraction leaves the
supported regular unit. The basis readers in any one slot
therefore sum to the regular support.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Equiv
open scoped Classical Kronecker

variable {C : Type*} [Fintype C] [DecidableEq C]

local notation "D" => (Fin 1 → C)

/-- The one-wire COPY unit is the sum of its basis points. -/
theorem oneWireBasisPoint_sum :
    (∑ d : D, oneWireBasisPoint d) = physicalCableUnit (C := C) 1 := by
  ext x t
  cases t
  simp [Matrix.sum_apply, oneWireBasisPoint, physicalCableUnit]

variable {n : ℕ}
variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R) (flip : SatisfiesCopyUnitFlip R)

local notation "q" => (n + 2)
local notation "H" => (Fin (n + 2) → C)
local notation "W" => (Fin (n + 3) → C)
local notation "I" => (1 : Matrix H H ℂ)
local notation "P" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)
local notation "η" => physicalRegularProductUnit (n := n) R square braid self fix natural
local notation "γ" => physicalRegularSlotMap (n := n) R square braid self fix natural
local notation "z" => physicalRegularSlotPoint (n := n) R square braid self fix natural
local notation "m" => physicalRegularProduct (n := n) R square braid self fix natural
local notation "A" => physicalRegularSlotBasisReader (n := n) R square braid self fix natural
local notation "U" => physicalRegularSlotCopy (n := n) R square braid self fix natural
local notation "v" => (Fin.appendEquiv (n + 2) 1 : H × D ≃ W)

include flip in
/-- Inserting the one-wire COPY unit in any slot gives the
unit of the regular algebra. -/
theorem physicalRegularSlotMap_unit (i : Fin q) :
    γ i * physicalCableUnit (C := C) 1 = η := by
  let J : Matrix W H ℂ := appendCopyUnitMatrix
  let F : Matrix W Unit ℂ := U i * η
  let Q : Matrix H H ℂ := P
  have adjQ : Qᴴ = Q :=
    physicalDistinctTupleProjection_adjoint R square braid self fix natural
  have readUnit : Jᴴ * U i = Q := by
    have read : (U i)ᴴ * J = Q :=
      physicalRegularSlotCopy_adjoint_appendUnit R square braid self fix natural i
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, adjQ] using
      congrArg Matrix.conjTranspose read
  have adjEntry (x y : H) (d : D) : Jᴴ x (v (y, d)) = if y = x then 1 else 0 := by
    have init : Fin.init (Fin.append y d) = y := by
      funext j
      exact Fin.append_left _ _ j
    rw [Matrix.conjTranspose_apply]
    change star (if Fin.init (Fin.append y d) = x then (1 : ℂ) else 0) = _
    rw [init]
    by_cases e : y = x <;> simp [e]
  have compare : γ i * physicalCableUnit (C := C) 1 = Jᴴ * F := by
    ext x t
    cases t
    change (∑ d : D, γ i x d * 1) = ∑ w : W, Jᴴ x w * F w ()
    simp only [mul_one]
    have reindex := Fintype.sum_equiv v
      (fun yd : H × D => (if yd.1 = x then (1 : ℂ) else 0) * F (v yd) ())
      (fun w : W => Jᴴ x w * F w ()) (by
        rintro ⟨y, d⟩
        rw [adjEntry])
    rw [← reindex, Fintype.sum_prod_type, Finset.sum_eq_single x]
    · simp only [ite_true, one_mul]
      apply Finset.sum_congr rfl
      intro d _
      exact (physicalRegularSlotChart_unitCoefficients R square braid self fix natural flip i x d).symm
    · intro y _ off
      simp [off]
    · simp
  have idem : Q * Q = Q := congrArg Subtype.val
    (physicalDistinctTupleProjection_idempotent (n := n) R square braid self fix natural)
  have unitSupport : Q * η = η := by
    unfold physicalRegularProductUnit
    change Q * (Q * _) = Q * _
    rw [← Matrix.mul_assoc Q, idem]
  rw [compare]
  change Jᴴ * (U i * η) = η
  rw [← Matrix.mul_assoc Jᴴ, readUnit, unitSupport]

end SymPlGH.CopyPartition
