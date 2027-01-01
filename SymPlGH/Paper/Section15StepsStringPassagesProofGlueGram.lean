module

public import SymPlGH.Paper.Section15StepsStringPassagesProofGlueSlide

/-!
# Section 15.11, Lemma 15.38 (7f): the input Gram of the gluing map (35c)

From the identities (35a) of the two concatenations `C` (`Glue35a`), `Θ_{S,S'} = d R F G C` has the Gram
matrix `Θ^* Θ = λ² P B₁₂ B₂₃ K₁' K₂' P`, `λ = |S|/q`: the contraction gives the raw tests,
`d^* d = E₁ E₂`, the cuts at the junctions compress them to the fine tests, and these slide through `C`.

* `gluing_gram`: `Θ^* Θ = λ² • gluingSourceGram`.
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
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)
  (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool)

theorem gluingSourceProj_eq : gluingSourceProj M k r S₀ b b' S₁ = glueSourceCut M k r S₀ b b' S₁ := rfl

theorem gluingBalance12_eq : gluingBalance12 M k S₀ b b' S₁ = glueB12 M k S₀ b b' S₁ := rfl

theorem gluingBalance23_eq : gluingBalance23 M k S₀ b b' S₁ = glueB23 M k S₀ b b' S₁ := by
  ext ⟨⟨u, v⟩, w⟩ ⟨⟨u', v'⟩, w'⟩
  simp only [gluingBalance23, glueB23, balanceWith, Matrix.submatrix_apply, Equiv.prodAssoc_apply,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Finset.mul_sum, smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- **(35c)**: from the identities (35a) of the concatenations, the Gram matrix of the gluing map is
`Θ^* Θ = λ² P B₁₂ B₂₃ K₁ K₂ P`, `λ = |S|/q`. -/
theorem gluing_gram (h : Glue35a M k r S₀ b b' S₁) :
    (gluing M k r S₀ b b' S₁)ᴴ * gluing M k r S₀ b b' S₁ = lamR pair ^ 2 • gluingSourceGram M k r S₀ b b' S₁ := by
  obtain ⟨-, hCP, hCC, -, hTh⟩ := h
  rw [gluingSourceGram, gluingSourceProj_eq, gluingBalance12_eq, gluingBalance23_eq]
  exact gluing_gram_of (lamR pair) _ (glueD M k S₀ b b' S₁) (glueR M k r S₀ b b' S₁) (glueF M k r S₀ b b' S₁)
    (glueG M k r S₀ b b' S₁) (glueTest1 M k S₀ b b' S₁) (glueTest2 M k S₀ b b' S₁) (glueFine1 M k S₀ b b' S₁)
    (glueFine2 M k S₀ b b' S₁) (glueConcat M k S₀ b b' S₁) (glueSourceCut M k r S₀ b b' S₁) (glueB12 M k S₀ b b' S₁)
    (glueB23 M k S₀ b b' S₁) (gluingFine1 M k S₀ b b' S₁) (gluingFine2 M k S₀ b b' S₁) hTh
    (glueD_gram M k S₀ b b' S₁) (glueR_herm M k r S₀ b b' S₁) (glueF_herm M k r S₀ b b' S₁)
    (glueG_herm M k r S₀ b b' S₁) (glueSourceCut_herm M k r S₀ b b' S₁) (glueF_idem M k r S₀ b b' S₁)
    (glueG_idem M k r S₀ b b' S₁) (glueR_glueF M k r S₀ b b' S₁) (glueR_glueG M k r S₀ b b' S₁)
    (glueF_glueG M k r S₀ b b' S₁) (glueF_fine1 r) (glueF_fine2 r) (glueG_fine1 r) (glueG_fine2 r) (glueF_test2 r)
    (glueF_test1 r) (glueG_test2 r) hCP hCC (glueFine_slide M k S₀ b b' S₁)

end Corner

end SymPlGH.Paper.Section15Steps
