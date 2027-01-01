module

public import SymPlGH.Problem.CaiChen.CaiChenMarginalCoordinateBound

/-!
# Fixed-language bit envelope for exact CSP marginals

The assignment sum can contain exponentially many terms, but its
coordinate numerators and common denominator have only linearly many
bits in the variable and constraint counts. This is a size theorem,
not an evaluation algorithm.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement

/-- Every exact original-language marginal coordinate has a field
word of size linear in the number of free suffix variables and
constraints. The constants come from the fixed finite language and
the fixed exact presentation. -/
theorem rawListWeight_suffixMarginal_fieldSize_le_counts
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (input : CheckedRawCSP L)
    (k : ℕ) (pre : List (Fin d))
    (hcount : pre.length + k =
      input.val.variableCount) :
    P.bitEncoding.size
      (suffixMarginal (rawListWeight L input) k pre) ≤
    2 * (P.dimension *
      (3 *
        (k * Nat.size d +
          2 * (input.val.constraints.length + 1) *
            Nat.size (L.heightBase P) + 4) + 4) + 1) := by
  let values := P.heightValues L.fieldValues
  let D := commonDenominator values
  let B := commonNumeratorBound values
  let C := L.heightBase P
  let m := input.val.constraints.length
  let R := P.dimension
  have hbound :=
    rawListWeight_suffixMarginal_coordinateBound
      P L input k pre hcount
  have hfield := P.fieldSize_le_of_coordinateBound hbound
  have hB : B ≤ C := L.heightBase_numerator_le P
  have hRB : R * B ≤ C := L.heightBase_step_le P
  have hD : D ≤ C := L.heightBase_denominator_le P
  have hprod : B * (R * B) ^ m ≤ C ^ (m + 1) := by
    calc
      B * (R * B) ^ m ≤ C * C ^ m :=
        Nat.mul_le_mul hB (Nat.pow_le_pow_left hRB _)
      _ = C ^ (m + 1) := by rw [pow_succ]; ring
  have hnum :
      d ^ k * (B * (R * B) ^ m) ≤
        d ^ k * C ^ (m + 1) :=
    Nat.mul_le_mul_left _ hprod
  have hden : D ^ (m + 1) ≤ C ^ (m + 1) :=
    Nat.pow_le_pow_left hD _
  have hnumSize :
      Nat.size (d ^ k * (B * (R * B) ^ m)) ≤
        k * Nat.size d +
          (m + 1) * Nat.size C + 2 := by
    have hsize := Nat.size_le_size hnum
    have hmul := natBitEncoding_size_mul_le
      (d ^ k) (C ^ (m + 1))
    have hpowD := natSize_pow_le d k
    have hpowC := natSize_pow_le C (m + 1)
    simp only [natBitEncoding_size_eq_natSize] at hmul
    omega
  have hdenSize :
      Nat.size (D ^ (m + 1)) ≤
        (m + 1) * Nat.size C + 1 :=
    (Nat.size_le_size hden).trans
      (natSize_pow_le C (m + 1))
  change P.bitEncoding.size
      (suffixMarginal (rawListWeight L input) k pre) ≤
    2 * (R * (3 *
      (k * Nat.size d + 2 * (m + 1) *
        Nat.size C + 4) + 4) + 1)
  calc
    P.bitEncoding.size
        (suffixMarginal (rawListWeight L input) k pre) ≤
      2 * (R *
        (3 * (Nat.size
          (d ^ k * (B * (R * B) ^ m)) +
          Nat.size (D ^ (m + 1)) + 1) + 4) + 1) := by
      simpa only [values, D, B, R, m] using hfield
    _ ≤ 2 * (R * (3 *
        (k * Nat.size d + 2 * (m + 1) *
          Nat.size C + 4) + 4) + 1) := by
      nlinarith

/-- One fixed affine cap in the original checked CSP word bounds
every arity-correct suffix marginal, uniformly across all splits and
prefixes. -/
theorem rawListWeight_suffixMarginal_fieldSize_le_source
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (input : CheckedRawCSP L)
    (k : ℕ) (pre : List (Fin d))
    (hcount : pre.length + k =
      input.val.variableCount) :
    P.bitEncoding.size
      (suffixMarginal (rawListWeight L input) k pre) ≤
    2 * (P.dimension *
      (3 * (2 * Nat.size (L.heightBase P) + 4) + 4) +
      1) +
    (6 * P.dimension *
      (Nat.size d + 2 * Nat.size (L.heightBase P))) *
        (checkedRawCSPBitEncoding L).size input := by
  let sourceBits :=
    (checkedRawCSPBitEncoding L).size input
  have hvars : input.val.variableCount ≤ sourceBits := by
    have hraw :=
      input.val.variableCount_le_complexityBitEncoding_size
    change input.val.variableCount ≤
      (CSP.RawInstance.complexityBitEncoding).size input.val
    exact hraw
  have hconstraints :
      input.val.constraints.length ≤ sourceBits := by
    have hraw :=
      input.val.constraints_length_le_complexityBitEncoding_size
    change input.val.constraints.length ≤
      (CSP.RawInstance.complexityBitEncoding).size input.val
    exact hraw
  have hk : k ≤ sourceBits := by omega
  let u := Nat.size d
  let v := Nat.size (L.heightBase P)
  have hku : k * u ≤ sourceBits * u :=
    Nat.mul_le_mul_right u hk
  have hmv : input.val.constraints.length * v ≤
      sourceBits * v :=
    Nat.mul_le_mul_right v hconstraints
  have hcounts :=
    rawListWeight_suffixMarginal_fieldSize_le_counts
      P L input k pre hcount
  dsimp only [sourceBits, u, v] at *
  nlinarith

end SymPlGH.Problem.CaiChen
