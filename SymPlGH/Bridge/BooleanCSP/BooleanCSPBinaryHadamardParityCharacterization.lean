module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPIsingBinaryNonProduct
/-!
# Low-arity Hadamard parity equations

Cai–Fu Proposition 2.26 and Lemma 2.27 identify unary and binary
matchgate signatures with the parity condition.  These equations
expand the unnormalized Boolean Hadamard transform and identify its
parity condition with the entrywise pattern.
The transform is purely algebraic here; no general matchgate predicate
or planar evaluator is asserted.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped BigOperators

variable {K : Type*} [Field K]

/-- The unnormalized Boolean Hadamard matrix. -/
def booleanHadamardEntry (row column : Fin 2) : K :=
  if row = 1 ∧ column = 1 then -1 else 1

/-- The Boolean Hadamard transform of a unary signature. -/
def booleanHadamardUnary (vector : Fin 2 → K) (row : Fin 2) : K :=
  ∑ column : Fin 2, booleanHadamardEntry row column * vector column

/-- The Boolean Hadamard transform on both ports of a binary
signature. -/
def booleanHadamardBinary
    (matrix : Fin 2 → Fin 2 → K) (row column : Fin 2) : K :=
  ∑ left : Fin 2, ∑ right : Fin 2,
    booleanHadamardEntry row left * matrix left right *
      booleanHadamardEntry column right

/-- The Hadamard transform of a unary vector at `0` is the sum of its entries. -/
@[simp] theorem booleanHadamardUnary_zero (vector : Fin 2 → K) :
    booleanHadamardUnary vector 0 = vector 0 + vector 1 := by
  simp [booleanHadamardUnary, booleanHadamardEntry,
    Fin.sum_univ_two]

/-- The Hadamard transform of a unary vector at `1` is the difference of its entries. -/
@[simp] theorem booleanHadamardUnary_one (vector : Fin 2 → K) :
    booleanHadamardUnary vector 1 = vector 0 - vector 1 := by
  simp [booleanHadamardUnary, booleanHadamardEntry,
    Fin.sum_univ_two]
  ring

/-- The `(0, 1)` entry of the Hadamard transform of a binary matrix `m` is `m 0 0 - m 0 1 + m 1 0 -
    m 1 1`. -/
@[simp] theorem booleanHadamardBinary_zero_one
    (matrix : Fin 2 → Fin 2 → K) :
    booleanHadamardBinary matrix 0 1 =
      matrix 0 0 - matrix 0 1 +
        matrix 1 0 - matrix 1 1 := by
  simp [booleanHadamardBinary, booleanHadamardEntry,
    Fin.sum_univ_two]
  ring

/-- The `(1, 0)` entry of the Hadamard transform of a binary matrix `m` is `m 0 0 + m 0 1 - m 1 0 -
    m 1 1`. -/
@[simp] theorem booleanHadamardBinary_one_zero
    (matrix : Fin 2 → Fin 2 → K) :
    booleanHadamardBinary matrix 1 0 =
      matrix 0 0 + matrix 0 1 -
        matrix 1 0 - matrix 1 1 := by
  simp [booleanHadamardBinary, booleanHadamardEntry,
    Fin.sum_univ_two]
  ring

/-- The `(0, 0)` entry of the Hadamard transform of a binary matrix is the sum of its entries. -/
@[simp] theorem booleanHadamardBinary_zero_zero
    (matrix : Fin 2 → Fin 2 → K) :
    booleanHadamardBinary matrix 0 0 =
      matrix 0 0 + matrix 0 1 +
        matrix 1 0 + matrix 1 1 := by
  simp [booleanHadamardBinary, booleanHadamardEntry,
    Fin.sum_univ_two]
  ring

/-- The `(1, 1)` entry of the Hadamard transform of a binary matrix `m` is `m 0 0 - m 0 1 - m 1 0 +
    m 1 1`. -/
@[simp] theorem booleanHadamardBinary_one_one
    (matrix : Fin 2 → Fin 2 → K) :
    booleanHadamardBinary matrix 1 1 =
      matrix 0 0 - matrix 0 1 -
        matrix 1 0 + matrix 1 1 := by
  simp [booleanHadamardBinary, booleanHadamardEntry,
    Fin.sum_univ_two]
  ring

end SymPlGH.Bridge
