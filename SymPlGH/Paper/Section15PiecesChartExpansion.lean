module

public import SymPlGH.Paper.Section15PiecesPassedSlice

/-!
# Expansion of a balanced chart in the original slices
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH.Evaluation.Odd.Record
open scoped Matrix Kronecker

variable {Λ Y H : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y] [Fintype H]

/-- On an elementary tensor the extension through the numbering is the
passed slice followed by left multiplication. -/
theorem balancedCore_left_slice (A : RegAlgebra Λ ℂ) (hA : A.Assoc)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (P : RefPassage Λ Y ℂ) (hL : P.PassLeft A) (hU : P.PassUnit A)
    (x : Λ → ℂ) (B : Matrix Y Y ℂ) :
    balancedCore A P ((leftMulR A x ⊗ₖ (1 : Matrix Y Y ℂ)) * ((1 : Matrix Λ Λ ℂ) ⊗ₖ B)) =
      (leftMulR A x ⊗ₖ (1 : Matrix Y Y ℂ)) * passedSlice P B := by
  refine rightLin_eq_of_unitCols A A.unit_mul P P hU
    (balancedCore_rightLinear A hA hmu P _) ?_ ?_
  · intro z
    rw [Matrix.mul_assoc, passedSlice_rightLinear A P B z, ← Matrix.mul_assoc,
      leftMul_comm_rightAct A hA P hL x z, Matrix.mul_assoc]
  · rw [balancedCore_mul_unitCols A hmu P hU, Matrix.mul_assoc, Matrix.mul_assoc,
      passedSlice_unitCols A P hU]

/-- Expansion on the whole lift. -/
theorem balancedCore_chartSliceSum (A : RegAlgebra Λ ℂ) (hA : A.Assoc)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (P : RefPassage Λ Y ℂ) (hL : P.PassLeft A) (hU : P.PassUnit A)
    (B : H → Matrix Y Y ℂ) (a : Λ × H → ℂ) :
    balancedCore A P (chartSliceSum A B a) =
      ∑ i, ∑ l, a (i,l) • ((leftMulR A (Pi.single i 1) ⊗ₖ (1 : Matrix Y Y ℂ)) * passedSlice P (B l)) := by
  change balancedCore A P (∑ i, ∑ l, a (i,l) • ((leftMulR A (Pi.single i 1) ⊗ₖ (1 : Matrix Y Y ℂ)) *
    ((1 : Matrix Λ Λ ℂ) ⊗ₖ B l))) = _
  simp only [map_sum, map_smul, balancedCore_left_slice A hA hmu P hL hU]

/-- In passed coordinates the test for preserving a piece is a commutation
test with the ordinary slices amplified on the last factor. -/
theorem passedSlice_comm_iff (P : RefPassage Λ Y ℂ) (B : Matrix Y Y ℂ)
    (G : Matrix (Λ × Y) (Λ × Y) ℂ) :
    G * passedSlice P B = passedSlice P B * G ↔
      passMatrix P G * (B ⊗ₖ (1 : Matrix Λ Λ ℂ)) =
        (B ⊗ₖ (1 : Matrix Λ Λ ℂ)) * passMatrix P G := by
  rw [← (passMatrix P).injective.eq_iff, passMatrix_mul, passMatrix_mul,
    passMatrix_passedSlice]

/-- Restriction of the numbered action to a piece. -/
theorem balancedCore_chartSliceSum_comm (A : RegAlgebra Λ ℂ) (hA : A.Assoc)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (P : RefPassage Λ Y ℂ) (hL : P.PassLeft A) (hU : P.PassUnit A)
    (B : H → Matrix Y Y ℂ) (G : Matrix (Λ × Y) (Λ × Y) ℂ)
    (hg : ∀ z, (leftMulR A z ⊗ₖ (1 : Matrix Y Y ℂ)) * G =
      G * (leftMulR A z ⊗ₖ (1 : Matrix Y Y ℂ)))
    (hb : ∀ l, passMatrix P G * (B l ⊗ₖ (1 : Matrix Λ Λ ℂ)) =
      (B l ⊗ₖ (1 : Matrix Λ Λ ℂ)) * passMatrix P G) (a : Λ × H → ℂ) :
    G * balancedCore A P (chartSliceSum A B a) = balancedCore A P (chartSliceSum A B a) * G := by
  rw [balancedCore_chartSliceSum A hA hmu P hL hU]
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  rw [← Matrix.mul_assoc, ← hg, Matrix.mul_assoc,
    (passedSlice_comm_iff P _ G).mpr (hb l), Matrix.mul_assoc]

end SymPlGH.Paper.Section15Steps

