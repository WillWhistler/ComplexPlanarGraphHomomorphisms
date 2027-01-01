module

public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveRationalTwoState
public import SymPlGH.Problem.GraphMatrix.GraphMatrixRectangularRankMinor
public import SymPlGH.Problem.GraphMatrix.GraphMatrixNaturalTwoStateHardRegion
public import SymPlGH.Problem.GraphMatrix.GraphMatrixSymmetricSupportComponent

/-!
# Nonnegative rational two-state hardness

Clearing a fixed common denominator preserves a positive off-diagonal
entry, a positive diagonal entry, and the nonzero two-by-two minor.
The natural two-state hard-region theorem therefore applies even when
one rational diagonal entry vanishes. The exact edge-count scalar
program transfers the result to every fixed presented field.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Statement

variable {d : ℕ}

private theorem twoStateNaturalEntries_first_pos
    (a b c : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hapos : 0 < a) :
    0 < (twoStateNaturalEntries a b c).1 := by
  have hD : (0 : ℚ) < twoStateDenominatorProduct a b c := by
    exact_mod_cast twoStateDenominatorProduct_pos a b c
  have hscaled := twoStateDenominatorProduct_matrix
    a b c ha hb hc 0 0
  have hs : ((twoStateNaturalEntries a b c).1 : ℚ) =
      (twoStateDenominatorProduct a b c : ℚ) * a := by
    simpa [positiveRationalTwoStateMatrix,
      positiveTwoStateMatrix] using hscaled.symm
  have hq : (0 : ℚ) <
      ((twoStateNaturalEntries a b c).1 : ℚ) := by
    rw [hs]
    exact mul_pos hD hapos
  exact_mod_cast hq

private theorem twoStateNaturalEntries_middle_pos
    (a b c : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hbpos : 0 < b) :
    0 < (twoStateNaturalEntries a b c).2.1 := by
  have hD : (0 : ℚ) < twoStateDenominatorProduct a b c := by
    exact_mod_cast twoStateDenominatorProduct_pos a b c
  have hscaled := twoStateDenominatorProduct_matrix
    a b c ha hb hc 0 1
  have hs : ((twoStateNaturalEntries a b c).2.1 : ℚ) =
      (twoStateDenominatorProduct a b c : ℚ) * b := by
    simpa [positiveRationalTwoStateMatrix,
      positiveTwoStateMatrix] using hscaled.symm
  have hq : (0 : ℚ) <
      ((twoStateNaturalEntries a b c).2.1 : ℚ) := by
    rw [hs]
    exact mul_pos hD hbpos
  exact_mod_cast hq

private theorem twoStateNaturalEntries_last_pos
    (a b c : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hcpos : 0 < c) :
    0 < (twoStateNaturalEntries a b c).2.2 := by
  have hD : (0 : ℚ) < twoStateDenominatorProduct a b c := by
    exact_mod_cast twoStateDenominatorProduct_pos a b c
  have hscaled := twoStateDenominatorProduct_matrix
    a b c ha hb hc 1 1
  have hs : ((twoStateNaturalEntries a b c).2.2 : ℚ) =
      (twoStateDenominatorProduct a b c : ℚ) * c := by
    simpa [positiveRationalTwoStateMatrix,
      positiveTwoStateMatrix] using hscaled.symm
  have hq : (0 : ℚ) <
      ((twoStateNaturalEntries a b c).2.2 : ℚ) := by
    rw [hs]
    exact mul_pos hD hcpos
  exact_mod_cast hq

/-- A symmetric rational two-state table with a positive connecting
edge, one positive loop, and nonzero determinant is sharply hard in
every fixed exact presentation. Either diagonal may be zero. -/
theorem nonnegativeRationalTwoStateStructuredSharpPComplete_exactField
    (P : Presentation d)
    (a b c : ℚ) (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c)
    (hdiag : 0 < a ∨ 0 < c)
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
  have hB : 0 < B :=
    twoStateNaturalEntries_middle_pos a b c ha hb.le hc hb
  have hdiagNat : 0 < A ∨ 0 < C := by
    rcases hdiag with hapos | hcpos
    · exact Or.inl (twoStateNaturalEntries_first_pos
        a b c ha hb.le hc hapos)
    · exact Or.inr (twoStateNaturalEntries_last_pos
        a b c ha hb.le hc hcpos)
  have hrankNat : A * C ≠ B * B :=
    twoStateNaturalEntries_rank_two
      a b c ha hb.le hc hrank
  have hsource : GraphMatrixStructuredSharpPComplete
      (P.graphDomain 2)
      (fun i j => (positiveTwoStateMatrix A B C i j : P.K)) := by
    apply graphMatrixStructuredSharpPComplete_naturalCast P
      (positiveTwoStateMatrix A B C)
    exact naturalTwoStateStructuredSharpPHard_of_hardRegion
      A B C hB hdiagNat hrankNat
  have hmatrix :
      (fun i j => (positiveTwoStateMatrix A B C i j : P.K)) =
      (fun i j => (D : P.K) *
        (positiveRationalTwoStateMatrix a b c i j : P.K)) := by
    funext i j
    have hq := twoStateDenominatorProduct_matrix
      a b c ha hb.le hc i j
    have hcast := congrArg (fun q : ℚ => (q : P.K)) hq.symm
    simpa only [Rat.cast_mul, Rat.cast_natCast] using hcast
  rw [hmatrix] at hsource
  exact graphMatrixStructuredSharpPComplete_of_scaled
    (P.graphDomain 2)
    (fun i j => (positiveRationalTwoStateMatrix a b c i j : P.K))
    (D : P.K) hsource

end SymPlGH.Problem.GraphMatrix
