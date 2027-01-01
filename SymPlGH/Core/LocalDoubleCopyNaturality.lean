module

public import SymPlGH.Core.LocalRegularCopyExchange
public import SymPlGH.Core.InterleavedCopyLocality

/-!
# Exchange through two independent copies

Moving the two old wires before copying is equivalent to
exchanging their two interleaved pairs afterwards. Both
movements use the given physical exchange.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Equiv
open scoped Classical

/-- Exchange two consecutive pairs of adjacent copied wires. -/
def exchangeCopiedPairs : Perm (Fin 4) :=
  adjacentSwap (1 : Fin 3) * adjacentSwap (2 : Fin 3) *
    adjacentSwap (0 : Fin 3) * adjacentSwap (1 : Fin 3)

variable {C : Type*} [Fintype C] [DecidableEq C]

local notation "D₀" => copyLastWireMatrix (C := C) (K := ℂ) (n := 0)
local notation "D₁" => copyLastWireMatrix (C := C) (K := ℂ) (n := 1)
local notation "D₂" => copyLastWireMatrix (C := C) (K := ℂ) (n := 2)
local notation "P" => copyFirstOfTwo (C := C)

/-- The interleaved COPY of two wires can be obtained by the two
successive COPY operations. -/
theorem interleavedCableCopy_two :
    interleavedCableCopy (C := C) 2 = D₂ * P := by
  ext y x
  rw [interleavedCableCopy_apply, copyLastWireMatrix_mul]
  change (if y = Core.interleavedCableCopyRow 2 x then (1 : ℂ) else 0) =
    if y (Fin.last 3) = y (Fin.last 2).castSucc then
      if Fin.init y = (![x 0, x 0, x 1] : Fin 3 → C) then 1 else 0
    else 0
  have reading : appendLastCopy (![x 0, x 0, x 1] : Fin 3 → C) = Core.interleavedCableCopyRow 2 x := by
    funext i
    fin_cases i <;> rfl
  have same : y = Core.interleavedCableCopyRow 2 x ↔
      y (Fin.last 3) = y (Fin.last 2).castSucc ∧ Fin.init y = (![x 0, x 0, x 1] : Fin 3 → C) := by
    rw [← reading, eq_comm (a := y), appendLastCopy_eq_iff]
  by_cases last : y (Fin.last 3) = y (Fin.last 2).castSucc
    <;> by_cases rest : Fin.init y = (![x 0, x 0, x 1] : Fin 3 → C)
    <;> simp [same, rest]

variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (natural : SatisfiesCopyNaturality R)

local notation "L" => placedExchange R (0 : Fin 2)
local notation "M" => placedExchange R (1 : Fin 2)
local notation "L₄" => placedExchange R (0 : Fin 3)
local notation "M₄" => placedExchange R (1 : Fin 3)
local notation "T₄" => placedExchange R (2 : Fin 3)
local notation "B" => interleavedCableCopy (C := C) 2

include natural in
/-- Copying the exchanged two-wire input gives the same map as
exchanging the pairs of copied outputs. -/
theorem exchangeCopiedPairs_interleavedCableCopy :
    physicalExchangeRepresentation R square braid exchangeCopiedPairs * B = B * R := by
  have forward : (L * M) * P = D₁ * R := by
    rw [← copyLastOfTwo_eq_copyLastWireMatrix]
    exact natural
  have front : appendWireMatrix R = L := by
    rw [appendWireMatrix_eq_localize, placedExchange]
    have ports : (Fin.castSuccEmb : Fin 2 ↪ Fin 3) = adjacentWirePorts (0 : Fin 2) := by
      apply Function.Embedding.ext
      intro i
      exact Fin.ext (Nat.zero_add i.val).symm
    rw [ports]
  have back : prefixWireMatrix 1 R = M := by
    rw [prefixWireMatrix_eq_localize, placedExchange]
    congr 1
  have placement : prefixWireMatrix 1 P = appendWireMatrix D₁ := by
    rw [copyFirstOfTwo_eq_appendWireMatrix, prefixWireMatrix_appendWireMatrix, prefixWireMatrix_copyLastWireMatrix]
  have first : (L₄ * M₄) * appendWireMatrix P = appendWireMatrix D₁ * L := by
    have read := congrArg appendWireMatrix forward
    rw [appendWireMatrix_mul, appendWireMatrix_mul, appendWireMatrix_mul,
      appendWireMatrix_placedExchange, appendWireMatrix_placedExchange, front] at read
    exact read
  have second : (M₄ * T₄) * appendWireMatrix D₁ = D₂ * M := by
    have read := congrArg (prefixWireMatrix 1) forward
    rw [prefixWireMatrix_mul, prefixWireMatrix_mul, prefixWireMatrix_mul, placement, back,
      prefixWireMatrix_placedExchange, prefixWireMatrix_placedExchange, prefixWireMatrix_copyLastWireMatrix] at read
    exact read
  have pairMove : physicalExchangeRepresentation R square braid exchangeCopiedPairs =
      M₄ * T₄ * L₄ * M₄ := by
    simp only [exchangeCopiedPairs, map_mul, physicalExchangeRepresentation_swap]
  rw [pairMove, interleavedCableCopy_two, ← independent_copyFirst_copyLast]
  calc
    _ = (M₄ * T₄) * ((L₄ * M₄) * appendWireMatrix P) * D₁ := by simp only [Matrix.mul_assoc]
    _ = ((M₄ * T₄) * appendWireMatrix D₁) * (L * D₁) := by rw [first]; simp only [Matrix.mul_assoc]
    _ = D₂ * (M * (L * D₁)) := by rw [second, Matrix.mul_assoc]
    _ = _ := by
      rw [← copyNaturality_first_mul_exchange R square natural, ← Matrix.mul_assoc, independent_copyFirst_copyLast]

end SymPlGH.CopyPartition
