module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixNaturalCastHardness
public import SymPlGH.Problem.GraphMatrix.GraphMatrixScalarAnswerProgram
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Ring.Rat

/-!
# Positive rational two-state graph matrices

Clearing the three fixed denominators turns a positive rational
two-state matrix into a positive natural matrix. The exact graph
scalar program and the proved natural two-state source then give a
nonadaptive sharp-hardness theorem over any fixed presentation.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Statement

variable {d : ℕ}

/-- The symmetric rational table with three entries. -/
def positiveRationalTwoStateMatrix (a b c : ℚ) :
    Fin 2 → Fin 2 → ℚ :=
  fun i j => if i = 0 then (if j = 0 then a else b)
    else if j = 0 then b else c

/-- A common positive denominator for the three entries. -/
def twoStateDenominatorProduct (a b c : ℚ) : ℕ :=
  a.den * b.den * c.den

/-- The integer numerators after clearing the fixed denominator. -/
def twoStateNaturalEntries (a b c : ℚ) : ℕ × ℕ × ℕ :=
  (a.num.toNat * b.den * c.den,
   b.num.toNat * a.den * c.den,
   c.num.toNat * a.den * b.den)

private alias rat_den_mul_eq_num := Rat.den_mul_eq_num

private theorem rat_num_toNat_cast_of_nonneg
    (q : ℚ) (hq : 0 ≤ q) :
    ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by
  have hn : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  exact_mod_cast Int.toNat_of_nonneg hn

private theorem rat_den_product_scaled
    (q r s : ℚ) (hq : 0 ≤ q) :
    ((q.den * r.den * s.den : ℕ) : ℚ) * q =
      ((q.num.toNat * r.den * s.den : ℕ) : ℚ) := by
  calc
    ((q.den * r.den * s.den : ℕ) : ℚ) * q =
        ((q.den : ℚ) * q) * (r.den : ℚ) * (s.den : ℚ) := by
      push_cast
      ring
    _ = (q.num : ℚ) * (r.den : ℚ) * (s.den : ℚ) := by
      rw [rat_den_mul_eq_num]
    _ = ((q.num.toNat * r.den * s.den : ℕ) : ℚ) := by
      rw [← rat_num_toNat_cast_of_nonneg q hq]
      push_cast
      ring

/-- Multiplying the rational table by the common denominator gives
the fixed natural three-entry table exactly. -/
theorem twoStateDenominatorProduct_matrix
    (a b c : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (i j : Fin 2) :
    (twoStateDenominatorProduct a b c : ℚ) *
        positiveRationalTwoStateMatrix a b c i j =
      ((positiveTwoStateMatrix
        (twoStateNaturalEntries a b c).1
        (twoStateNaturalEntries a b c).2.1
        (twoStateNaturalEntries a b c).2.2 i j : ℕ) : ℚ) := by
  fin_cases i <;> fin_cases j
  · simpa [positiveRationalTwoStateMatrix,
      positiveTwoStateMatrix, twoStateDenominatorProduct,
      twoStateNaturalEntries] using
        rat_den_product_scaled a b c ha
  · simpa [positiveRationalTwoStateMatrix,
      positiveTwoStateMatrix, twoStateDenominatorProduct,
      twoStateNaturalEntries, Nat.mul_comm,
      Nat.mul_left_comm, Nat.mul_assoc] using
        rat_den_product_scaled b a c hb
  · simpa [positiveRationalTwoStateMatrix,
      positiveTwoStateMatrix, twoStateDenominatorProduct,
      twoStateNaturalEntries, Nat.mul_comm,
      Nat.mul_left_comm, Nat.mul_assoc] using
        rat_den_product_scaled b a c hb
  · simpa [positiveRationalTwoStateMatrix,
      positiveTwoStateMatrix, twoStateDenominatorProduct,
      twoStateNaturalEntries, Nat.mul_comm,
      Nat.mul_left_comm, Nat.mul_assoc] using
        rat_den_product_scaled c a b hc

/-- The common denominator is positive independently of the entry
values. -/
theorem twoStateDenominatorProduct_pos (a b c : ℚ) :
    0 < twoStateDenominatorProduct a b c := by
  exact Nat.mul_pos (Nat.mul_pos a.pos b.pos) c.pos

/-- Positive rational entries yield positive cleared natural entries. -/
theorem twoStateNaturalEntries_pos
    (a b c : ℚ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < (twoStateNaturalEntries a b c).1 ∧
      0 < (twoStateNaturalEntries a b c).2.1 ∧
        0 < (twoStateNaturalEntries a b c).2.2 := by
  have hna : 0 < a.num.toNat := by
    have h := Rat.num_pos.mpr ha
    omega
  have hnb : 0 < b.num.toNat := by
    have h := Rat.num_pos.mpr hb
    omega
  have hnc : 0 < c.num.toNat := by
    have h := Rat.num_pos.mpr hc
    omega
  simp only [twoStateNaturalEntries]
  exact ⟨Nat.mul_pos (Nat.mul_pos hna b.pos) c.pos,
    Nat.mul_pos (Nat.mul_pos hnb a.pos) c.pos,
    Nat.mul_pos (Nat.mul_pos hnc a.pos) b.pos⟩

/-- Clearing a nonzero rational two-by-two determinant preserves
the nonzero natural minor. -/
theorem twoStateNaturalEntries_rank_two
    (a b c : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hrank : a * c ≠ b * b) :
    (twoStateNaturalEntries a b c).1 *
        (twoStateNaturalEntries a b c).2.2 ≠
      (twoStateNaturalEntries a b c).2.1 *
        (twoStateNaturalEntries a b c).2.1 := by
  intro heq
  let D : ℚ := twoStateDenominatorProduct a b c
  let A : ℕ := (twoStateNaturalEntries a b c).1
  let B : ℕ := (twoStateNaturalEntries a b c).2.1
  let C : ℕ := (twoStateNaturalEntries a b c).2.2
  have hA : D * a = (A : ℚ) := by
    simpa [D, A, positiveRationalTwoStateMatrix,
      positiveTwoStateMatrix] using
      twoStateDenominatorProduct_matrix a b c ha hb hc 0 0
  have hB : D * b = (B : ℚ) := by
    simpa [D, B, positiveRationalTwoStateMatrix,
      positiveTwoStateMatrix] using
      twoStateDenominatorProduct_matrix a b c ha hb hc 0 1
  have hC : D * c = (C : ℚ) := by
    simpa [D, C, positiveRationalTwoStateMatrix,
      positiveTwoStateMatrix] using
      twoStateDenominatorProduct_matrix a b c ha hb hc 1 1
  have hminor : D ^ 2 * (a * c) = D ^ 2 * (b * b) := by
    calc
      D ^ 2 * (a * c) = (D * a) * (D * c) := by ring
      _ = (A : ℚ) * (C : ℚ) := by rw [hA, hC]
      _ = (B : ℚ) * (B : ℚ) := by exact_mod_cast heq
      _ = D ^ 2 * (b * b) := by rw [← hB]; ring
  have hD : D ≠ 0 := by
    dsimp [D]
    exact_mod_cast (Nat.ne_of_gt (twoStateDenominatorProduct_pos a b c))
  exact hrank ((mul_left_cancel₀ (pow_ne_zero 2 hD) hminor))

/-- Every positive rank-two symmetric rational two-state graph
matrix is sharply hard over a fixed exact presentation. -/
theorem positiveRationalTwoStateStructuredSharpPComplete_exactField
    (P : Presentation d)
    (a b c : ℚ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hrank : a * c ≠ b * b) :
    GraphMatrixStructuredSharpPComplete (P.graphDomain 2)
      (fun i j => (positiveRationalTwoStateMatrix a b c i j : P.K)) := by
  let D := twoStateDenominatorProduct a b c
  let A := (twoStateNaturalEntries a b c).1
  let B := (twoStateNaturalEntries a b c).2.1
  let C := (twoStateNaturalEntries a b c).2.2
  letI : CharZero P.K :=
    charZero_of_injective_algebraMap
      (algebraMap ℚ P.K).injective
  obtain ⟨hA, hB, hC⟩ :=
    twoStateNaturalEntries_pos a b c ha hb hc
  have hrankNat := twoStateNaturalEntries_rank_two
    a b c ha.le hb.le hc.le hrank
  have hsource := positiveTwoStateStructuredSharpPComplete_exactField
    P A B C hA hB hC hrankNat
  have hmatrix :
      (fun i j => (positiveTwoStateMatrix A B C i j : P.K)) =
      (fun i j => (D : P.K) *
        (positiveRationalTwoStateMatrix a b c i j : P.K)) := by
    funext i j
    have hq := twoStateDenominatorProduct_matrix
      a b c ha.le hb.le hc.le i j
    have hcast := congrArg (fun q : ℚ => (q : P.K)) hq.symm
    simpa only [Rat.cast_mul, Rat.cast_natCast] using hcast
  rw [hmatrix] at hsource
  exact graphMatrixStructuredSharpPComplete_of_scaled
    (P.graphDomain 2)
    (fun i j => (positiveRationalTwoStateMatrix a b c i j : P.K))
    (D : P.K) hsource

end SymPlGH.Problem.GraphMatrix
