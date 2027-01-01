module

public import SymPlGH.Paper.Section15StepsStringPassagesProofGlueActions
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnGlueData
/-!
# Section 15.11, Lemma 15.38 (7g) on the other side: the gluing map commutes with the two actions

The two sides exchanged (Lemma 15.39): the pieces `d`, `C`, `P` of the gluing map `Θ_{S,S'}` of mirror strings carry
the left and the right action of the list algebra of the lists `listL k` on the source to those on the target, so
`Θ_{S,S'}` commutes with both actions.

* `glueSourceCut_leftColumn`, `glueConcat_leftColumn`, `glueD_leftColumn` and the right forms;
* `gluing_adjLeftColumn`, `gluing_adjRightColumn`.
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

local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "XX" => strType q (S₀ ++ [b])
local notation "YY" => strType q (b' :: S₁)
local notation "JJ" => Fin q × Fin q
local notation "TT" => strType q ((S₀ ++ [b]) ++ (b' :: S₁))
local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass

theorem gluing_eq_piecesColumn :
    gluingC M k r S₀ b b' S₁ =
      returning (mirrorKindCharts M) (listL k) pR ((S₀ ++ [b]) ++ (b' :: S₁)) * glueDColumn M k S₀ b b' S₁ *
        (glueConcatColumn M k S₀ b b' S₁ * glueSourceCutColumn M k r S₀ b b' S₁) := by
  simp only [gluingC, glueDColumn, glueConcatColumn, glueSourceCutColumn]
  erw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [returning, returnProj, Matrix.mul_assoc]

/-- The left action on the first factor of the source of `Θ`. -/
abbrev glueSrcLeftColumn (η : ListTupC M k → ℂ) :
    Matrix (((ListTupC M k × XX) × (ListTupC M k × JJ)) × (ListTupC M k × YY))
      (((ListTupC M k × XX) × (ListTupC M k × JJ)) × (ListTupC M k × YY)) ℂ :=
  (adjLeft (Y := XX) (OF) (listL k) η ⊗ₖ (1 : Matrix (ListTupC M k × JJ) (ListTupC M k × JJ) ℂ)) ⊗ₖ
    (1 : Matrix (ListTupC M k × YY) (ListTupC M k × YY) ℂ)

/-- The right action on the last factor of the source of `Θ`. -/
abbrev glueSrcRightColumn (η : ListTupC M k → ℂ) :
    Matrix (((ListTupC M k × XX) × (ListTupC M k × JJ)) × (ListTupC M k × YY))
      (((ListTupC M k × XX) × (ListTupC M k × JJ)) × (ListTupC M k × YY)) ℂ :=
  (1 : Matrix ((ListTupC M k × XX) × (ListTupC M k × JJ)) ((ListTupC M k × XX) × (ListTupC M k × JJ)) ℂ) ⊗ₖ
    adjRight (OF) (listL k) ((mirrorKindCharts M).strCarrier (b' :: S₁)) η

theorem glueSourceCut_leftColumn (η : ListTupC M k → ℂ) :
    glueSourceCutColumn M k r S₀ b b' S₁ * glueSrcLeftColumn M k S₀ b b' S₁ η =
      glueSrcLeftColumn M k S₀ b b' S₁ η * glueSourceCutColumn M k r S₀ b b' S₁ := by
  have h := (returning_comm (mirrorKindCharts M) (listL k) pR (S₀ ++ [b]) (pR_centralColumn M k r) η).1
  rw [glueSourceCutColumn, glueSrcLeftColumn, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, h]
  simp only [Matrix.mul_one, Matrix.one_mul]

theorem glueSourceCut_rightColumn (η : ListTupC M k → ℂ) :
    glueSourceCutColumn M k r S₀ b b' S₁ * glueSrcRightColumn M k S₀ b b' S₁ η =
      glueSrcRightColumn M k S₀ b b' S₁ η * glueSourceCutColumn M k r S₀ b b' S₁ := by
  have h := (returning_comm (mirrorKindCharts M) (listL k) pR (b' :: S₁) (pR_centralColumn M k r) η).2
  rw [glueSourceCutColumn, glueSrcRightColumn, ← mul_kronecker_mul, ← mul_kronecker_mul, h]
  simp only [Matrix.mul_one, Matrix.one_mul]

theorem glueConcat_leftColumn (η : ListTupC M k → ℂ) :
    glueConcatColumn M k S₀ b b' S₁ * glueSrcLeftColumn M k S₀ b b' S₁ η =
      adjLeft (Y := (XX × JJ) × YY) (OF) (listL k) η * glueConcatColumn M k S₀ b b' S₁ := by
  have h1 : (concatGen (listL k) ((mirrorKindCharts M).strCarrier (S₀ ++ [b])) (Y := JJ) ⊗ₖ
        (1 : Matrix (ListTupC M k × YY) (ListTupC M k × YY) ℂ)) * glueSrcLeftColumn M k S₀ b b' S₁ η =
      (adjLeft (Y := XX × JJ) (OF) (listL k) η ⊗ₖ (1 : Matrix (ListTupC M k × YY) (ListTupC M k × YY) ℂ)) *
        (concatGen (listL k) ((mirrorKindCharts M).strCarrier (S₀ ++ [b])) (Y := JJ) ⊗ₖ
          (1 : Matrix (ListTupC M k × YY) (ListTupC M k × YY) ℂ)) := by
    rw [glueSrcLeftColumn, ← mul_kronecker_mul, ← mul_kronecker_mul,
      concatGen_adjLeft (sort := listL k) (Pc := (mirrorKindCharts M).strCarrier (S₀ ++ [b])) (Y := JJ) η,
      Matrix.mul_one]
  rw [glueConcat_eqColumn, Matrix.mul_assoc, h1, ← Matrix.mul_assoc,
    concatGen_adjLeft (sort := listL k) (Pc := glueCarrierXJColumn M S₀ b) (Y := YY) η, Matrix.mul_assoc]

theorem glueConcat_rightColumn (η : ListTupC M k → ℂ) :
    glueConcatColumn M k S₀ b b' S₁ * glueSrcRightColumn M k S₀ b b' S₁ η =
      adjRight (OF) (listL k) (glueCarrierColumn M S₀ b b' S₁) η * glueConcatColumn M k S₀ b b' S₁ := by
  have h1 : (concatGen (listL k) ((mirrorKindCharts M).strCarrier (S₀ ++ [b])) (Y := JJ) ⊗ₖ
        (1 : Matrix (ListTupC M k × YY) (ListTupC M k × YY) ℂ)) * glueSrcRightColumn M k S₀ b b' S₁ η =
      ((1 : Matrix (ListTupC M k × (XX × JJ)) (ListTupC M k × (XX × JJ)) ℂ) ⊗ₖ
          adjRight (OF) (listL k) ((mirrorKindCharts M).strCarrier (b' :: S₁)) η) *
        (concatGen (listL k) ((mirrorKindCharts M).strCarrier (S₀ ++ [b])) (Y := JJ) ⊗ₖ
          (1 : Matrix (ListTupC M k × YY) (ListTupC M k × YY) ℂ)) := by
    rw [glueSrcRightColumn, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one]
  rw [glueConcat_eqColumn, Matrix.mul_assoc, h1, ← Matrix.mul_assoc,
    concatGen_adjRight (sort := listL k) (Pc := glueCarrierXJColumn M S₀ b) (Y := YY)
      ((mirrorKindCharts M).strCarrier (b' :: S₁)) η, Matrix.mul_assoc]

theorem glueD_leftColumn (η : ListTupC M k → ℂ) :
    glueDColumn M k S₀ b b' S₁ * adjLeft (Y := (XX × JJ) × YY) (OF) (listL k) η =
      adjLeft (Y := TT) (OF) (listL k) η * glueDColumn M k S₀ b b' S₁ := by
  rw [glueDColumn, adjLeft, adjLeft, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_one]

theorem glueD_rightColumn (η : ListTupC M k → ℂ) :
    glueDColumn M k S₀ b b' S₁ * adjRight (OF) (listL k) (glueCarrierColumn M S₀ b b' S₁) η =
      adjRight (OF) (listL k) ((mirrorKindCharts M).strCarrier ((S₀ ++ [b]) ++ (b' :: S₁))) η *
        glueDColumn M k S₀ b b' S₁ :=
  adjRight_carrierHom (listL k) (glueCarrierColumn M S₀ b b' S₁)
    ((mirrorKindCharts M).strCarrier ((S₀ ++ [b]) ++ (b' :: S₁))) _ (thetaContract_homColumn M S₀ b b' S₁) η

/-- **`Θ` carries the left action on `𝒩 ⊗ S` to the left action on `𝒩 ⊗ S S'`.** -/
theorem gluing_adjLeftColumn (η : ListTupC M k → ℂ) :
    gluingC M k r S₀ b b' S₁ * glueSrcLeftColumn M k S₀ b b' S₁ η =
      adjLeft (Y := TT) (OF) (listL k) η * gluingC M k r S₀ b b' S₁ := by
  have hT := (returning_comm (mirrorKindCharts M) (listL k) pR ((S₀ ++ [b]) ++ (b' :: S₁)) (pR_centralColumn M k r) η).1
  rw [gluing_eq_piecesColumn]
  set Rt := returning (mirrorKindCharts M) (listL k) pR ((S₀ ++ [b]) ++ (b' :: S₁))
  calc Rt * glueDColumn M k S₀ b b' S₁ * (glueConcatColumn M k S₀ b b' S₁ * glueSourceCutColumn M k r S₀ b b' S₁) *
        glueSrcLeftColumn M k S₀ b b' S₁ η
      = Rt * (glueDColumn M k S₀ b b' S₁ * (glueConcatColumn M k S₀ b b' S₁ *
          (glueSourceCutColumn M k r S₀ b b' S₁ * glueSrcLeftColumn M k S₀ b b' S₁ η))) := by
        simp only [Matrix.mul_assoc]
    _ = Rt * (glueDColumn M k S₀ b b' S₁ * ((glueConcatColumn M k S₀ b b' S₁ * glueSrcLeftColumn M k S₀ b b' S₁ η) *
          glueSourceCutColumn M k r S₀ b b' S₁)) := by
        rw [glueSourceCut_leftColumn, Matrix.mul_assoc]
    _ = (Rt * adjLeft (Y := TT) (OF) (listL k) η) * glueDColumn M k S₀ b b' S₁ *
          (glueConcatColumn M k S₀ b b' S₁ * glueSourceCutColumn M k r S₀ b b' S₁) := by
        rw [glueConcat_leftColumn]; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (glueDColumn M k S₀ b b' S₁) (adjLeft (Y := (XX × JJ) × YY) (OF) (listL k) η), glueD_leftColumn]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hT]; simp only [Matrix.mul_assoc]

/-- **`Θ` carries the right action on `𝒩 ⊗ S'` to the right action on `𝒩 ⊗ S S'`.** -/
theorem gluing_adjRightColumn (η : ListTupC M k → ℂ) :
    gluingC M k r S₀ b b' S₁ * glueSrcRightColumn M k S₀ b b' S₁ η =
      adjRight (OF) (listL k) ((mirrorKindCharts M).strCarrier ((S₀ ++ [b]) ++ (b' :: S₁))) η *
        gluingC M k r S₀ b b' S₁ := by
  have hT := (returning_comm (mirrorKindCharts M) (listL k) pR ((S₀ ++ [b]) ++ (b' :: S₁)) (pR_centralColumn M k r) η).2
  rw [gluing_eq_piecesColumn]
  set Rt := returning (mirrorKindCharts M) (listL k) pR ((S₀ ++ [b]) ++ (b' :: S₁))
  calc Rt * glueDColumn M k S₀ b b' S₁ * (glueConcatColumn M k S₀ b b' S₁ * glueSourceCutColumn M k r S₀ b b' S₁) *
        glueSrcRightColumn M k S₀ b b' S₁ η
      = Rt * (glueDColumn M k S₀ b b' S₁ * (glueConcatColumn M k S₀ b b' S₁ *
          (glueSourceCutColumn M k r S₀ b b' S₁ * glueSrcRightColumn M k S₀ b b' S₁ η))) := by
        simp only [Matrix.mul_assoc]
    _ = Rt * (glueDColumn M k S₀ b b' S₁ * ((glueConcatColumn M k S₀ b b' S₁ * glueSrcRightColumn M k S₀ b b' S₁ η) *
          glueSourceCutColumn M k r S₀ b b' S₁)) := by
        rw [glueSourceCut_rightColumn, Matrix.mul_assoc]
    _ = (Rt * adjRight (OF) (listL k) ((mirrorKindCharts M).strCarrier ((S₀ ++ [b]) ++ (b' :: S₁))) η) *
          glueDColumn M k S₀ b b' S₁ * (glueConcatColumn M k S₀ b b' S₁ * glueSourceCutColumn M k r S₀ b b' S₁) := by
        rw [glueConcat_rightColumn]; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (glueDColumn M k S₀ b b' S₁) (adjRight (OF) (listL k) (glueCarrierColumn M S₀ b b' S₁) η),
          glueD_rightColumn]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hT]; simp only [Matrix.mul_assoc]

theorem glueSrcLeft_starColumn (η : ListTupC M k → ℂ) :
    ∃ η', (adjLeft (Y := TT) (OF) (listL k) η)ᴴ = adjLeft (Y := TT) (OF) (listL k) η' ∧
      (glueSrcLeftColumn M k S₀ b b' S₁ η)ᴴ = glueSrcLeftColumn M k S₀ b b' S₁ η' := by
  obtain ⟨η', h, -⟩ := adjLeft_star (Y := TT) (OF) (listL k) η
  refine ⟨η', ?_, ?_⟩
  · rw [adjLeft, adjLeft, conjTranspose_kronecker, conjTranspose_one, h]
  · rw [glueSrcLeftColumn, glueSrcLeftColumn, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
      conjTranspose_one, adjLeft, adjLeft, conjTranspose_kronecker, conjTranspose_one, h]

theorem glueSrcRight_starColumn (η : ListTupC M k → ℂ) :
    ∃ η', (adjRight (OF) (listL k) ((mirrorKindCharts M).strCarrier ((S₀ ++ [b]) ++ (b' :: S₁))) η)ᴴ =
        adjRight (OF) (listL k) ((mirrorKindCharts M).strCarrier ((S₀ ++ [b]) ++ (b' :: S₁))) η' ∧
      (glueSrcRightColumn M k S₀ b b' S₁ η)ᴴ = glueSrcRightColumn M k S₀ b b' S₁ η' := by
  obtain ⟨η', h⟩ := listRight_star (OF) (listL k) η
  refine ⟨η', ?_, ?_⟩
  · rw [adjRight_eq_conj, adjRight_eq_conj, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_kronecker, conjTranspose_one, h, Matrix.mul_assoc]
  · rw [glueSrcRightColumn, glueSrcRightColumn, conjTranspose_kronecker, conjTranspose_one, adjRight_eq_conj,
      adjRight_eq_conj, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_kronecker, conjTranspose_one, h, Matrix.mul_assoc]

end Corner

end SymPlGH.Paper.Section15Steps
