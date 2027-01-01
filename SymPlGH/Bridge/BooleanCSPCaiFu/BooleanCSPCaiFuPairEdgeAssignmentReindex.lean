module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPairChordOriginalPorts
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuParityMaskTransfer

/-!
# Reindexing two selected physical edge bits

The whole-instance adjacent action changes the two incidence bits
entering one selected right row. A finite-assignment involution
transfers those changes to the parity rows while leaving every other
edge coordinate fixed. This module supplies the exact bijection and
finite-sum reindexing; table and parity-row comparison come later.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Core.CaiFu
open scoped BigOperators

/-- Flipping a bit twice gives the bit back. -/
theorem caiFuPairFlipBit_involutive (bit : Fin 2) :
    caiFuPairFlipBit (caiFuPairFlipBit bit) = bit := by
  fin_cases bit <;> rfl

/-- Flip the two named physical edge bits, with a repeated edge
flipped only once. For two distinct right-row ports the names are
distinct by unit incidence. -/
def caiFuPairFlipEdgeAssignment {edgeCount : ℕ}
    (first second : Fin edgeCount)
    (bits : Fin edgeCount → Fin 2) : Fin edgeCount → Fin 2 :=
  fun edge =>
    if edge = first ∨ edge = second then
      caiFuPairFlipBit (bits edge) else bits edge

/-- Flipping the two selected edge bits twice gives the assignment back. -/
theorem caiFuPairFlipEdgeAssignment_involutive
    {edgeCount : ℕ}
    (first second : Fin edgeCount)
    (bits : Fin edgeCount → Fin 2) :
    caiFuPairFlipEdgeAssignment first second
      (caiFuPairFlipEdgeAssignment first second bits) = bits := by
  funext edge
  by_cases hselected : edge = first ∨ edge = second
  · simp [caiFuPairFlipEdgeAssignment, hselected,
      caiFuPairFlipBit_involutive]
  · simp [caiFuPairFlipEdgeAssignment, hselected]

/-- The same toggle is its own inverse on the entire physical edge
assignment type, including empty edge sets and repeated names. -/
def caiFuPairFlipEdgeAssignmentEquiv {edgeCount : ℕ}
    (first second : Fin edgeCount) :
    (Fin edgeCount → Fin 2) ≃ (Fin edgeCount → Fin 2) where
  toFun := caiFuPairFlipEdgeAssignment first second
  invFun := caiFuPairFlipEdgeAssignment first second
  left_inv := caiFuPairFlipEdgeAssignment_involutive first second
  right_inv := caiFuPairFlipEdgeAssignment_involutive first second

/-- Exact finite-sum change of variables used by the f-row flip
versus parity-row pair-chord value comparison. -/
theorem caiFuPairFlipEdgeAssignment_sum
    {F : Type} [AddCommMonoid F]
    {edgeCount : ℕ}
    (first second : Fin edgeCount)
    (term : (Fin edgeCount → Fin 2) → F) :
    (∑ bits : Fin edgeCount → Fin 2, term bits) =
      ∑ bits : Fin edgeCount → Fin 2,
        term (caiFuPairFlipEdgeAssignment first second bits) := by
  exact Fintype.sum_equiv
    (caiFuPairFlipEdgeAssignmentEquiv first second).symm
    term (fun bits => term
      (caiFuPairFlipEdgeAssignment first second bits))
    (by
      intro bits
      exact congrArg term
        ((caiFuPairFlipEdgeAssignmentEquiv first second).apply_symm_apply
          bits).symm)

/-- At one ordered left row, the change of Hamming parity is exactly
the number of its ports carrying one of the two selected physical
edge names. This is independent of the row's shape or degree. -/
theorem caiFuPairFlipEdgeAssignment_rowWeight_mod_two
    {edgeCount : ℕ}
    (ports : List (Fin edgeCount))
    (first second : Fin edgeCount)
    (bits : Fin edgeCount → Fin 2) :
    booleanHammingWeight
      (fun port : Fin ports.length =>
        caiFuPairFlipEdgeAssignment first second bits
          (ports.get port)) % 2 =
      (booleanHammingWeight
          (fun port : Fin ports.length => bits (ports.get port)) +
        caiFuMaskWeight
          (fun port : Fin ports.length =>
            decide (ports.get port = first ∨
              ports.get port = second))) % 2 := by
  let selected : Fin ports.length → Bool :=
    fun port => decide (ports.get port = first ∨
      ports.get port = second)
  let old : Fin ports.length → Fin 2 :=
    fun port => bits (ports.get port)
  have hpoint : caiFuMaskedFlip selected old =
      (fun port : Fin ports.length =>
        caiFuPairFlipEdgeAssignment first second bits
          (ports.get port)) := by
    funext port
    simp [selected, old, caiFuMaskedFlip,
      caiFuPairFlipEdgeAssignment]
  rw [← hpoint]
  exact caiFuMaskedFlip_weight_mod_two selected old

end SymPlGH.Bridge
