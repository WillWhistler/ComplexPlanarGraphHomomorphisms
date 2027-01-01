module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma56PairAlgebra

/-!
# Two sign corrections in the sparse crossed four-port case

The crossed coefficients at `0101` and `1010` are signs. Correcting
ports one and zero respectively makes both coefficients one. The
top coefficient becomes their product times the original top entry.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core.CaiFu

variable {K : Type} [Field K]

/-- The four supported words of the crossed four-port normal form. -/
def caiFuSparseCrossTopTable (top : K) (bits : Fin 4 → Fin 2) : K :=
  if bits = ![0,0,0,0] ∨ bits = ![0,1,0,1] ∨ bits = ![1,0,1,0] then 1
  else if bits = ![1,1,1,1] then top else 0

/-- Correct the `1010` coefficient at port zero and the `0101`
coefficient at port one. -/
def caiFuSparseCrossNormalizedTable
    (table : (Fin 4 → Fin 2) → K) (bits : Fin 4 → Fin 2) : K :=
  (if bits 0 = 0 then 1 else table ![1,0,1,0]) *
    (if bits 1 = 0 then 1 else table ![0,1,0,1]) * table bits

private theorem sparseCross_allWords (bits : Fin 4 → Fin 2) :
    bits = ![0,0,0,0] ∨ bits = ![0,0,0,1] ∨
    bits = ![0,0,1,0] ∨ bits = ![0,0,1,1] ∨
    bits = ![0,1,0,0] ∨ bits = ![0,1,0,1] ∨
    bits = ![0,1,1,0] ∨ bits = ![0,1,1,1] ∨
    bits = ![1,0,0,0] ∨ bits = ![1,0,0,1] ∨
    bits = ![1,0,1,0] ∨ bits = ![1,0,1,1] ∨
    bits = ![1,1,0,0] ∨ bits = ![1,1,0,1] ∨
    bits = ![1,1,1,0] ∨ bits = ![1,1,1,1] := by
  decide +revert

/-- The unit-top normal form is the usual crossing relation: port
zero equals port two, and port one equals port three. -/
theorem caiFuSparseCrossTopTable_one_crossing (bits : Fin 4 → Fin 2) :
    caiFuSparseCrossTopTable (1 : K) bits =
      if bits 0 = bits 2 ∧ bits 1 = bits 3 then 1 else 0 := by
  rcases sparseCross_allWords bits with h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h <;> subst bits <;>
    simp [caiFuSparseCrossTopTable]

/-- The exact sparse crossed table after the two sign corrections.
The top entry is `top * gamma * beta`; no division or ambient
normalization is used. -/
theorem caiFuSparseCrossNormalizedTable_eq
    (table : (Fin 4 → Fin 2) → K)
    (even : FourEvenSupport table)
    (vacuum : table ![0,0,0,0] = 1)
    (h0011 : table ![0,0,1,1] = 0)
    (h0110 : table ![0,1,1,0] = 0)
    (h1001 : table ![1,0,0,1] = 0)
    (h1100 : table ![1,1,0,0] = 0)
    (betaSquare : (table ![0,1,0,1]) ^ 2 = 1)
    (gammaSquare : (table ![1,0,1,0]) ^ 2 = 1) :
    caiFuSparseCrossNormalizedTable table =
      caiFuSparseCrossTopTable
        (table ![1,1,1,1] * table ![1,0,1,0] * table ![0,1,0,1]) := by
  have h0001 : table ![0,0,0,1] = 0 := even _ (by decide)
  have h0010 : table ![0,0,1,0] = 0 := even _ (by decide)
  have h0100 : table ![0,1,0,0] = 0 := even _ (by decide)
  have h0111 : table ![0,1,1,1] = 0 := even _ (by decide)
  have h1000 : table ![1,0,0,0] = 0 := even _ (by decide)
  have h1011 : table ![1,0,1,1] = 0 := even _ (by decide)
  have h1101 : table ![1,1,0,1] = 0 := even _ (by decide)
  have h1110 : table ![1,1,1,0] = 0 := even _ (by decide)
  funext bits
  rcases sparseCross_allWords bits with h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h <;> subst bits <;>
    simp [caiFuSparseCrossNormalizedTable, caiFuSparseCrossTopTable,
      vacuum, h0001, h0010, h0011, h0100, h0110, h0111,
      h1000, h1001, h1011, h1100, h1101, h1110,
      ← pow_two, betaSquare, gammaSquare, mul_comm, mul_assoc]

/-- The original nonmatchgate determinant defect excludes the
negative unit top after both crossed coefficients are normalized. -/
theorem caiFuSparseCrossTop_ne_neg_one
    (table : (Fin 4 → Fin 2) → K)
    (vacuum : table ![0,0,0,0] = 1)
    (h0011 : table ![0,0,1,1] = 0)
    (h0110 : table ![0,1,1,0] = 0)
    (h1001 : table ![1,0,0,1] = 0)
    (h1100 : table ![1,1,0,0] = 0)
    (betaSquare : (table ![0,1,0,1]) ^ 2 = 1)
    (gammaSquare : (table ![1,0,1,0]) ^ 2 = 1)
    (defect : caiFuFourOuterDet table - caiFuFourInnerDet table ≠ 0) :
    table ![1,1,1,1] * table ![1,0,1,0] *
      table ![0,1,0,1] ≠ -1 := by
  let d := table ![1,1,1,1]
  let beta := table ![0,1,0,1]
  let gamma := table ![1,0,1,0]
  have hbg : (beta * gamma) ^ 2 = 1 := by
    rw [mul_pow, betaSquare, gammaSquare, one_mul]
  have hbgNonzero : beta * gamma ≠ 0 := by
    intro zero
    rw [zero] at hbg
    norm_num at hbg
  have hdet : d + beta * gamma ≠ 0 := by
    simpa [d, beta, gamma, caiFuFourOuterDet,
      caiFuFourInnerDet, vacuum, h0011, h0110, h1001, h1100]
      using defect
  intro negative
  have hnegative : d * gamma * beta = -1 := by
    simpa [d, beta, gamma, mul_comm, mul_left_comm, mul_assoc]
      using negative
  have productZero : (d + beta * gamma) * (beta * gamma) = 0 := by
    calc
      _ = (d * gamma * beta) + (beta * gamma) ^ 2 := by ring
      _ = (d * gamma * beta) + 1 := by rw [hbg]
      _ = 0 := by rw [hnegative]; ring
  exact hdet ((mul_eq_zero.mp productZero).resolve_right hbgNonzero)

/-- The remaining possible normalized tops are zero, one, a square
root of minus one, or a nonzero value outside the fourth roots. -/
theorem caiFuSparseCrossTop_cases (top : K) (notNegative : top ≠ -1) :
    top = 0 ∨ top = 1 ∨ top ^ 2 = -1 ∨
      (top ≠ 0 ∧ top ^ 4 ≠ 1) := by
  by_cases zero : top = 0
  · exact Or.inl zero
  by_cases fourth : top ^ 4 = 1
  · have square : (top ^ 2) ^ 2 = 1 := by
      simpa [← pow_mul] using fourth
    rcases sq_eq_one_iff.mp square with unit | imaginary
    · rcases sq_eq_one_iff.mp unit with positive | negative
      · exact Or.inr (Or.inl positive)
      · exact (notNegative negative).elim
    · exact Or.inr (Or.inr (Or.inl imaginary))
  · exact Or.inr (Or.inr (Or.inr ⟨zero, fourth⟩))

end SymPlGH.Bridge
