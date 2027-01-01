module

public import SymPlGH.Paper.Section15PairsOfLoopsConjGradeZeroPairs

/-!
# Lemma 15.66: the products of `J′` and of `J` agree after the pairs of grade zero in `J`

The projection `𝖡 ⊗ 𝖡` of the string `𝖢 𝖢` commutes with the part of grade zero of the string
(`gradeZeroPairProj_comm`), so `(𝖡 ⊗ 𝖡) E_J` lies in the part of grade zero with both letters in `𝖡`, and the
products of `J′` and of `J` agree after it (`conjPairsMul_gradeZeroPairs_pairLoops`):
`v̄ (((𝖡 ⊗ 𝖡) E_J) ⊗ E_J) = v (((𝖡 ⊗ 𝖡) E_J) ⊗ E_J)`.

Paper: Lemma 15.66.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

theorem bankMap_gradeZeroPairProj :
    BankMap (BankWire.string d (pairWord true)) (BankWire.string d (pairWord true)) (gradeZeroPairProj d) :=
  bankMap_juxt d (bankMap_gradeZeroProj d _) (bankMap_gradeZeroProj d _)

/-- **`𝖡 ⊗ 𝖡` commutes with the part of grade zero of `𝖢 𝖢`.** -/
theorem gradeZeroPairProj_comm :
    gradeZeroPairProj d * gradeZeroProj d (pairWord true) = gradeZeroProj d (pairWord true) * gradeZeroPairProj d := by
  have hB := bankMap_gradeZeroPairProj d
  exact commute_of_common_fixed (gradeZeroPairProj_isOrth d) (gradeZeroProj_isOrth d _)
    (finitePowerRays_of_bankMap d (((hB.comp (bankMap_gradeZeroProj d _)).comp hB).congr
      (by simp only [Matrix.mul_assoc]))) (stringOnes_ne' d _)
    (gradeZeroPairProj_ones d) (gradeZeroProj_ones d _)

/-- **The products of `J′` and of `J` agree after `(𝖡 ⊗ 𝖡) E_J ⊗ E_J`.** -/
theorem conjPairsMul_gradeZeroPairs_pairLoops :
    conjPairsMul d * ((gradeZeroPairProj d * pairLoopsProj d true) ⊗ₖ pairLoopsProj d true) =
      pairsMul d true * ((gradeZeroPairProj d * pairLoopsProj d true) ⊗ₖ pairLoopsProj d true) := by
  refine conjPairsMul_mul_kron_of_gradeZeroPairs d _ _ ?_ ?_
  · rw [← Matrix.mul_assoc, ← gradeZeroPairProj_comm, Matrix.mul_assoc, (pairLoopsProj_spec d true).2.2.1]
  · rw [← Matrix.mul_assoc, (gradeZeroPairProj_isOrth d).idempotent]

end SymPlGH.Paper.Section15Steps
