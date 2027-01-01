module

public import SymPlGH.Core.Physical.PhysicalRegularOpenedPoint
public import SymPlGH.Core.RightMultiplicationPointProducts

/-!
# The projections of an opened code point

The slot readers are a family of mutually orthogonal
projections resolving the regular support. Consequently the
opened point projection is block diagonal in the physical
chart, with its slot readers on the diagonal.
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
local notation "z" => physicalRegularSlotPoint (n := n) R square braid self fix natural
local notation "Ω" => physicalRegularOpeningMatrix (n := n) R square braid self fix natural
local notation "readAt[" p "," i "]" => (m * insertRightUnit (z p i))

include flip in
/-- The slot readouts are Hermitian orthogonal projections, and
their sum is the identity on the supported regular algebra. -/
theorem physicalRegularPoint_readers (full : Fintype.card C = q)
    (p : Matrix H₁ Unit ℂ) (point : OneWireCopyPoint p) :
    (∀ i : Fin q, (readAt[p, i])ᴴ = readAt[p, i]) ∧
      (∀ i j : Fin q, readAt[p, i] * readAt[p, j] = if i = j then readAt[p, i] else 0) ∧
      (∑ i : Fin q, readAt[p, i]) = P := by
  have laws := physicalRegularProduct_specialDaggerFrobenius (n := n) R square braid self fix natural flip
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [← physicalRegularSlotPoint_rightRead R square braid self fix natural flip]
    exact physicalRegularSlotPoint_read_hermitian R square braid self fix natural p point i
  · intro i j
    rw [rightMultiplicationPoint_product m (z p j) (z p i) laws.assoc,
      physicalRegularSlotPoint_product R square braid self fix natural flip full p point]
    by_cases equal : i = j
    · subst j
      simp
    · simp only [equal, Ne.symm equal, ite_false]
      have zero : insertRightUnit (0 : Matrix H Unit ℂ) = 0 := by
        rw [insertRightUnit, Matrix.kronecker_zero]
        ext
        rfl
      rw [zero, Matrix.mul_zero]
  · have slotSum : (∑ i : Fin q, insertRightUnit (z p i)) =
        insertRightUnit (∑ i : Fin q, z p i) := by
      ext ⟨x, y⟩ w
      rw [Matrix.sum_apply]
      change (∑ i : Fin q, I x w * z p i y ()) = I x w * (∑ i : Fin q, z p i) y ()
      rw [Matrix.sum_apply, Finset.mul_sum]
    rw [← Matrix.mul_sum, slotSum, physicalRegularSlotPoint_sum R square braid self fix natural flip full p point]
    exact laws.rightUnit

end SymPlGH.CopyPartition
