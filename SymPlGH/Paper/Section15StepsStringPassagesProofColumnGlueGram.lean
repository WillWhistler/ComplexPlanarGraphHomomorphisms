module

public import SymPlGH.Paper.Section15StepsStringPassagesProofGlueGram
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnGlueSlide
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnGlueCutsPass
/-!
# Section 15.11, Lemma 15.38 (7f) on the other side: the Gram matrix of the source of the gluing map (35c)

The two sides exchanged (Lemma 15.39): the pieces of the source of `Θ_{S,S'}` for mirror strings, cut by the place
`p = γ_𝔩(e_{rsup})`, are the factors of the source Gram matrix `P B₁₂ B₂₃ K₁' K₂' P` of the fine test on the other
side.

* `gluingSourceProj_eqColumn`, `gluingBalance12_eqColumn`, `gluingBalance23_eqColumn`: the pieces;
* `gluing_gramColumn`: `Θ^* Θ = λ'² P B₁₂ B₂₃ K₁' K₂' P`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)
  (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool)

theorem gluingSourceProj_eqColumn : gluingSourceProjColumn M k r S₀ b b' S₁ = glueSourceCutColumn M k r S₀ b b' S₁ := rfl

theorem gluingBalance12_eqColumn : gluingBalance12Column M k S₀ b b' S₁ = glueB12Column M k S₀ b b' S₁ := rfl

theorem gluingBalance23_eqColumn : gluingBalance23Column M k S₀ b b' S₁ = glueB23Column M k S₀ b b' S₁ := by
  ext ⟨⟨u, v⟩, w⟩ ⟨⟨u', v'⟩, w'⟩
  simp only [gluingBalance23Column, glueB23Column, balanceWith, Matrix.submatrix_apply, Equiv.prodAssoc_apply,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Finset.mul_sum, smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- **(35c)**: from the identities (35a) of the concatenations, the Gram matrix of the gluing map is
`Θ^* Θ = λ² P B₁₂ B₂₃ K₁ K₂ P`, `λ = |T|/q`. -/
theorem gluing_gramColumn (h : Glue35aColumn M k r S₀ b b' S₁) :
    (gluingC M k r S₀ b b' S₁)ᴴ * gluingC M k r S₀ b b' S₁ = lamRColumn pair ^ 2 • gluingSourceGramColumn M k r S₀ b b' S₁ := by
  obtain ⟨-, hCP, hCC, -, hTh⟩ := h
  rw [gluingSourceGramColumn, gluingSourceProj_eqColumn, gluingBalance12_eqColumn, gluingBalance23_eqColumn]
  exact gluing_gram_of (lamRColumn pair) _ (glueDColumn M k S₀ b b' S₁) (glueRColumn M k r S₀ b b' S₁) (glueFColumn M k r S₀ b b' S₁)
    (glueGColumn M k r S₀ b b' S₁) (glueTest1Column M k S₀ b b' S₁) (glueTest2Column M k S₀ b b' S₁) (glueFine1Column M k S₀ b b' S₁)
    (glueFine2Column M k S₀ b b' S₁) (glueConcatColumn M k S₀ b b' S₁) (glueSourceCutColumn M k r S₀ b b' S₁) (glueB12Column M k S₀ b b' S₁)
    (glueB23Column M k S₀ b b' S₁) (gluingFine1Column M k S₀ b b' S₁) (gluingFine2Column M k S₀ b b' S₁) hTh
    (glueD_gramColumn M k S₀ b b' S₁) (glueR_hermColumn M k r S₀ b b' S₁) (glueF_hermColumn M k r S₀ b b' S₁)
    (glueG_hermColumn M k r S₀ b b' S₁) (glueSourceCut_hermColumn M k r S₀ b b' S₁) (glueF_idemColumn M k r S₀ b b' S₁)
    (glueG_idemColumn M k r S₀ b b' S₁) (glueR_glueFColumn M k r S₀ b b' S₁) (glueR_glueGColumn M k r S₀ b b' S₁)
    (glueF_glueGColumn M k r S₀ b b' S₁) (glueF_fine1Column r) (glueF_fine2Column r) (glueG_fine1Column r) (glueG_fine2Column r) (glueF_test2Column r)
    (glueF_test1Column r) (glueG_test2Column r) hCP hCC (glueFine_slideColumn M k S₀ b b' S₁)

end Corner

end SymPlGH.Paper.Section15Steps
