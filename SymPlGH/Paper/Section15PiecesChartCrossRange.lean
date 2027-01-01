module

public import SymPlGH.Paper.Section15BundlesLabelsActPairMul
public import SymPlGH.Paper.Section15StepsBundlesProductObject
public import SymPlGH.Paper.Section15StepsSymmetryPassages

/-!
# The crossing of the pair of grade-zero algebras through a doubled wire

The passage keeps the two grade-zero factors of the chart separately. On their range
it also intertwines the grade-zero projection of the wire they cross.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- The crossing through the whole doubled wire keeps the two grade-zero factors. -/
theorem chart_stringCross_keeps :
    stringCross d (pairWord true) (loopWord true) *
        ((gradeZeroProj d (loopWord true) ⊗ₖ gradeZeroProj d (loopWord true)).submatrix
          (pairSplit d true) (pairSplit d true) ⊗ₖ
          (1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ)) =
      ((1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ) ⊗ₖ
        (gradeZeroProj d (loopWord true) ⊗ₖ gradeZeroProj d (loopWord true)).submatrix
          (pairSplit d true) (pairSplit d true)) * stringCross d (pairWord true) (loopWord true) := by
  have h := keeps_gradeZero (stringWireA d (loopWord true)) (loopWord true)
    (GradeZeroString.ofActual d _ (gradeZeroProj_actual d _)) (stringOnes_ne d (loopWord true))
    (fun l _ => stringWireA_ones d (loopWord true) l.1)
  exact (stringPass_append_keeps (d := d) (stringWireA d (loopWord true)).pass
    (A := loopWord true) (B := loopWord true) (Eq.symm h) (Eq.symm h)).symm

/-- The crossing intertwines the projections onto grade zero in all three factors. -/
theorem chart_stringCross_grade :
    stringCross d (pairWord true) (loopWord true) *
        ((gradeZeroProj d (loopWord true) ⊗ₖ gradeZeroProj d (loopWord true)).submatrix
          (pairSplit d true) (pairSplit d true) ⊗ₖ gradeZeroProj d (loopWord true)) =
      (gradeZeroProj d (loopWord true) ⊗ₖ
        (gradeZeroProj d (loopWord true) ⊗ₖ gradeZeroProj d (loopWord true)).submatrix
          (pairSplit d true) (pairSplit d true)) * stringCross d (pairWord true) (loopWord true) := by
  let P := gradeZeroProj d (loopWord true)
  let D := (P ⊗ₖ P).submatrix (pairSplit d true) (pairSplit d true)
  let F := gradeZeroProj d (pairWord true)
  let C := stringCross d (pairWord true) (loopWord true)
  let I : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ := 1
  have hFD : F * D = D := gradeZeroProj_append_juxtProj d (loopWord true) (loopWord true)
  have he : C * (F ⊗ₖ P) = (P ⊗ₖ F) * C :=
    stringCross_intertwine (loopWord true) (pairWord true)
      (GradeZeroString.ofActual d _ (gradeZeroProj_actual d _))
      (GradeZeroString.ofActual d _ (gradeZeroProj_actual d _))
  have hk : C * (D ⊗ₖ I) = (I ⊗ₖ D) * C := chart_stringCross_keeps d
  calc C * (D ⊗ₖ P) = C * (F ⊗ₖ P) * (D ⊗ₖ I) := by
          rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hFD, show P * I = P from Matrix.mul_one P]
    _ = (P ⊗ₖ D) * C := by
          rw [he, Matrix.mul_assoc, hk, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hFD,
            show P * I = P from Matrix.mul_one P]

/-- Read through any isometry onto the chart pair, the crossing lands in the same range. -/
theorem chart_stringCross_loop_iota {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {ι : Matrix (stringWire d (pairWord true)) Xo ℂ} (hι : ιᴴ * ι = 1)
    (hp : ι * ιᴴ = (gradeZeroProj d (loopWord true) ⊗ₖ gradeZeroProj d (loopWord true)).submatrix
      (pairSplit d true) (pairSplit d true)) :
    ((1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ) ⊗ₖ (ι * ιᴴ)) *
        stringCross d (pairWord true) (loopWord true) *
        (ι ⊗ₖ (1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ)) =
      stringCross d (pairWord true) (loopWord true) *
        (ι ⊗ₖ (1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ)) := by
  have h := chart_stringCross_keeps d
  rw [← hp] at h
  rw [← h, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_assoc ι, hι,
    Matrix.mul_one, Matrix.mul_one]

end SymPlGH.Paper.Section15Steps
