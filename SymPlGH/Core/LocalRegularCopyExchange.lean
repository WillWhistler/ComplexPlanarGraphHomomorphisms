module

public import SymPlGH.Core.PrefixWireMatrix
public import SymPlGH.Core.LocalCopyNaturality

/-!
# Exchanging copies of two adjacent slots

COPY naturality rewrites a COPY transported through the preceding
slot. The two orders of copying the slots then differ by exactly
the exchange of the two new wires.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- Prefixing `m` wires to a placed exchange shifts its position by `m`. -/
theorem prefixWireMatrix_placedExchange {r : ℕ} (m : ℕ)
    (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (i : Fin r) :
    prefixWireMatrix m (placedExchange R i) = placedExchange R (Fin.natAdd m i) := by
  rw [prefixWireMatrix_eq_localize, placedExchange, placedExchange, localizeMatrix_trans]
  have ports : (adjacentWirePorts i).trans (Fin.natAddEmb m) =
      adjacentWirePorts (Fin.natAdd m i) := by
    apply Function.Embedding.ext
    intro j
    exact Fin.ext ((Nat.add_assoc m i.val j.val).symm)
  rw [ports]

/-- Appending a wire to the exchange placed at `i` gives the exchange placed at the same position
    in one more wire. -/
theorem appendWireMatrix_placedExchange {r : ℕ}
    (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (i : Fin r) :
    appendWireMatrix (placedExchange R i) = placedExchange R i.castSucc := by
  rw [appendWireMatrix_eq_localize, placedExchange, placedExchange, localizeMatrix_trans]
  congr 1

local notation "D₀" => copyLastWireMatrix (C := C) (K := ℂ) (n := 0)
local notation "D₁" => copyLastWireMatrix (C := C) (K := ℂ) (n := 1)
local notation "D₂" => copyLastWireMatrix (C := C) (K := ℂ) (n := 2)
local notation "P" => copyFirstOfTwo (C := C)

omit [Fintype C] in
/-- The local last-wire COPY is the supported rectangular
duplication at width two. -/
theorem copyLastOfTwo_eq_copyLastWireMatrix : copyLastOfTwo (C := C) = D₁ := by
  ext y x
  change (if y = ![x 0, x 1, x 1] then (1 : ℂ) else 0) =
    (if appendLastCopy x = y then 1 else 0)
  have same : appendLastCopy x = ![x 0, x 1, x 1] := by
    funext j
    fin_cases j <;> rfl
  rw [same]
  by_cases eq : y = (![x 0, x 1, x 1] : Fin 3 → C)
  · subst y
    simp
  · simp [eq, Ne.symm eq]

omit [Fintype C] in
/-- Copying the first wire keeps the second wire unchanged. -/
theorem copyFirstOfTwo_eq_appendWireMatrix : P = appendWireMatrix D₀ := by
  ext y x
  rw [appendWireMatrix_apply]
  change (if y = ![x 0, x 0, x 1] then (1 : ℂ) else 0) =
    (if y 2 = x 1 then if appendLastCopy (Fin.init x) = Fin.init y then 1 else 0 else 0)
  have read : y = ![x 0, x 0, x 1] ↔
      y 2 = x 1 ∧ appendLastCopy (Fin.init x) = Fin.init y := by
    constructor
    · rintro rfl
      exact ⟨rfl, by funext j; fin_cases j <;> rfl⟩
    · rintro ⟨tail, two⟩
      funext j
      fin_cases j
      · exact (congrFun two (0 : Fin 2)).symm
      · exact (congrFun two (1 : Fin 2)).symm
      · exact tail
  by_cases tail : y 2 = x 1 <;> by_cases two : appendLastCopy (Fin.init x) = Fin.init y <;>
    simp [read, tail, two]

/-- Independently copying two wires can be performed in either order. -/
theorem independent_copyFirst_copyLast :
    appendWireMatrix P * D₁ = D₂ * P := by
  ext y x
  rw [mul_copyLastWireMatrix, copyLastWireMatrix_mul, appendWireMatrix_apply, appendLastCopy_init]
  have position : appendLastCopy x (Fin.last 2) = x 1 := Fin.snoc_last _ _
  rw [position]
  by_cases exactCopy : Fin.init y = (![x 0, x 0, x 1] : Fin 3 → C)
  · have same : y (Fin.last 2).castSucc = x 1 := congrFun exactCopy (2 : Fin 3)
    rw [same]
  · have zero : P (Fin.init y) x = 0 := ite_eq_right exactCopy
    rw [zero, ite_self, ite_self]

variable (R : Matrix (Fin 2 → C) (Fin 2 → C) ℂ) (square : R * R = 1)
  (natural : SatisfiesCopyNaturality R)

local notation "L" => placedExchange R (0 : Fin 2)
local notation "M" => placedExchange R (1 : Fin 2)
local notation "T" => placedExchange R (2 : Fin 3)

/-- The COPY of the left slot, with its copy placed after the
right slot and the old slots restored to their original order. -/
def localRegularLeftCopy : Matrix (Fin 3 → C) (Fin 2 → C) ℂ := L * D₁ * R

include square natural in
/-- The reverse form of COPY naturality follows from involutivity. -/
theorem copyNaturality_first_mul_exchange :
    P * R = M * (L * D₁) := by
  have squareL : L * L = 1 := by rw [placedExchange, ← map_mul, square, map_one]
  have squareM : M * M = 1 := by rw [placedExchange, ← map_mul, square, map_one]
  have forward : (L * M) * P = D₁ * R := by
    rw [← copyLastOfTwo_eq_copyLastWireMatrix]
    exact natural
  have rotated : (L * M) * (P * R) = D₁ := by
    rw [← Matrix.mul_assoc, forward, Matrix.mul_assoc, square, Matrix.mul_one]
  calc
    _ = (M * (L * L) * M) * (P * R) := by rw [squareL, Matrix.mul_one, squareM, Matrix.one_mul]
    _ = M * (L * ((L * M) * (P * R))) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [rotated]

include square natural in
/-- When both old slots are copied, exchanging the new wires
interchanges the order in which the copies were made. -/
theorem localRegularCopy_exchange :
    T * (appendWireMatrix (localRegularLeftCopy R) * D₁) =
      appendWireMatrix D₁ * localRegularLeftCopy R := by
  have squareL : L * L = 1 := by rw [placedExchange, ← map_mul, square, map_one]
  have forward : (L * M) * P = D₁ * R := by
    rw [← copyLastOfTwo_eq_copyLastWireMatrix]
    exact natural
  have left : localRegularLeftCopy R = M * P := by
    rw [localRegularLeftCopy, Matrix.mul_assoc, ← forward, ← Matrix.mul_assoc L, ← Matrix.mul_assoc L,
      squareL, Matrix.one_mul]
  have mirror := copyNaturality_first_mul_exchange R square natural
  have lead : prefixWireMatrix 1 P = appendWireMatrix D₁ := by
    rw [copyFirstOfTwo_eq_appendWireMatrix, prefixWireMatrix_appendWireMatrix, prefixWireMatrix_copyLastWireMatrix]
  have place : prefixWireMatrix 1 R = M := by
    rw [prefixWireMatrix_eq_localize, placedExchange]
    congr 1
  have tail : appendWireMatrix D₁ * M = T * (appendWireMatrix M * D₂) := by
    have read := congrArg (prefixWireMatrix 1) mirror
    rw [prefixWireMatrix_mul, prefixWireMatrix_mul, prefixWireMatrix_mul, lead, place,
      prefixWireMatrix_placedExchange, prefixWireMatrix_placedExchange, prefixWireMatrix_copyLastWireMatrix] at read
    rw [appendWireMatrix_placedExchange]
    exact read
  calc
    _ = T * (appendWireMatrix M * (appendWireMatrix P * D₁)) := by
      rw [left, appendWireMatrix_mul, Matrix.mul_assoc]
    _ = T * (appendWireMatrix M * (D₂ * P)) := by rw [independent_copyFirst_copyLast]
    _ = (appendWireMatrix D₁ * M) * P := by rw [tail]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [left, Matrix.mul_assoc]

end SymPlGH.CopyPartition
