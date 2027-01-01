module

public import SymPlGH.Paper.Section15StepsStringPassagesProofGlueCutsPass
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnGlueLaws
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnContract
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnGlueCuts
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnBase
/-!
# Section 15.11, Lemma 15.38 (7g) on the other side: the cuts pass the concatenations

The two sides exchanged (Lemma 15.39): the place `p = γ_𝔩(e_{rsup})` is a central idempotent of the list algebra of
the lists `listL k`, so the cuts of the factors pass the concatenations of the gluing map of the mirror strings,
`C P = R F G C`, and with `Q d = d R` the gluing map has the form `Θ = d R F G C` (part of (35a)).

* `glueF_eq_junctionColumn`, `glueG_eq_junctionColumn`, `glue_cutsColumn`, `gluing_eqColumn`, `glue35aColumn`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
open scoped Matrix Kronecker ComplexOrder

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

theorem glueF_eq_junctionColumn :
    glueFColumn M k r S₀ b b' S₁ =
      (junctionGen (listL k) ((mirrorKindCharts M).strCarrier (S₀ ++ [b])) (Y := JJ)
          (placeOne (OF) (listL k) r charts.left.referenceClass) ⊗ₖ (1 : Matrix YY YY ℂ)).submatrix
        (genSplit (listL k)) (genSplit (listL k)) := by
  ext ⟨t, ⟨x, j⟩, y⟩ ⟨t', ⟨x', j'⟩, y'⟩
  simp only [glueFColumn, junctionGen, genSplit, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Equiv.prodAssoc_symm_apply]
  try ring

theorem glueG_eq_junctionColumn :
    glueGColumn M k r S₀ b b' S₁ =
      junctionGen (listL k) (glueCarrierXJColumn M S₀ b) (Y := YY) (placeOne (OF) (listL k) r charts.left.referenceClass) := by
  ext ⟨t, xj, y⟩ ⟨t', xj', y'⟩
  simp only [glueGColumn, junctionGen, genSplit, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Equiv.prodAssoc_symm_apply]

/-- **(35a), the cuts**: `C P = R F G C`. -/
theorem glue_cutsColumn :
    glueConcatColumn M k S₀ b b' S₁ * glueSourceCutColumn M k r S₀ b b' S₁ =
      glueRColumn M k r S₀ b b' S₁ * glueFColumn M k r S₀ b b' S₁ * glueGColumn M k r S₀ b b' S₁ * glueConcatColumn M k S₀ b b' S₁ := by
  set p := placeOne (OF) (listL k) r charts.left.referenceClass with hpdef
  have hc := pR_centralColumn M k r
  have hp := pR_idemColumn M k r
  set PX := (mirrorKindCharts M).strCarrier (S₀ ++ [b]) with hPX
  set PY := (mirrorKindCharts M).strCarrier (b' :: S₁) with hPY
  set PXJ := glueCarrierXJColumn M S₀ b with hPXJ
  have cut1 := concatGen_cut (listL k) PX (M.AR.tensor M.AR) p hc hp
  have cut2 := concatGen_cut (listL k) PXJ PY p hc hp
  have jc1 := junctionGen_comm_adjRight (listL k) PX (M.AR.tensor M.AR) p hc
  have jc2 := junctionGen_comm_adjRight (listL k) PXJ PY p hc p
  have mlc := concatGen_mul_left_comm (listL k) PXJ (Y := YY) (junctionGen (listL k) PX (Y := JJ) p)
    (fun η => (jc1 η).symm)
  have hFG := glueF_glueGColumn M k r S₀ b b' S₁
  have e1 : glueConcatColumn M k S₀ b b' S₁ * glueSourceCutColumn M k r S₀ b b' S₁ =
      concatGen (listL k) PXJ (Y := YY) *
        ((returnProj (OF) (listL k) PXJ p ⊗ₖ returnProj (OF) (listL k) PY p) *
          (junctionGen (listL k) PX (Y := JJ) p ⊗ₖ (1 : Matrix (ListTupC M k × YY) (ListTupC M k × YY) ℂ))) *
        (concatGen (listL k) PX (Y := JJ) ⊗ₖ (1 : Matrix (ListTupC M k × YY) (ListTupC M k × YY) ℂ)) := by
    have hlJr : adjLeft (Y := XX × JJ) (OF) (listL k) p * junctionGen (listL k) PX (Y := JJ) p *
        adjRight (OF) (listL k) (PX.tensor (M.AR.tensor M.AR)) p =
        returnProj (OF) (listL k) PXJ p * junctionGen (listL k) PX (Y := JJ) p := by
      rw [returnProj, Matrix.mul_assoc, Matrix.mul_assoc, jc1 p]
    rw [glueConcat_eqColumn, glueSourceCutColumn, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
    change concatGen (listL k) PXJ (Y := YY) * ((concatGen (listL k) PX (Y := JJ) *
      (returnProj (OF) (listL k) PX p ⊗ₖ returnProj (OF) (listL k) (M.AR.tensor M.AR) p)) ⊗ₖ
        returnProj (OF) (listL k) PY p) = _
    rw [cut1, hlJr]
    conv_rhs => rw [Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
  rw [e1, ← Matrix.mul_assoc, cut2, Matrix.mul_assoc _ (concatGen _ _), mlc, ← glueF_eq_junctionColumn M k r S₀ b b' S₁,
    ← glueG_eq_junctionColumn M k r S₀ b b' S₁]
  have hG : glueGColumn M k r S₀ b b' S₁ * adjRight (OF) (listL k) (PXJ.tensor PY) p =
      adjRight (OF) (listL k) (PXJ.tensor PY) p * glueGColumn M k r S₀ b b' S₁ := by
    rw [glueG_eq_junctionColumn]; exact jc2
  rw [glueConcat_eqColumn, glueRColumn, returnProj]
  calc adjLeft (Y := (XX × JJ) × YY) (OF) (listL k) p * glueGColumn M k r S₀ b b' S₁ *
        adjRight (OF) (listL k) (PXJ.tensor PY) p *
        (glueFColumn M k r S₀ b b' S₁ * concatGen (listL k) PXJ (Y := YY)) *
        (concatGen (listL k) PX (Y := JJ) ⊗ₖ (1 : Matrix (ListTupC M k × YY) (ListTupC M k × YY) ℂ))
      = adjLeft (Y := (XX × JJ) × YY) (OF) (listL k) p * adjRight (OF) (listL k) (PXJ.tensor PY) p *
          (glueGColumn M k r S₀ b b' S₁ * glueFColumn M k r S₀ b b' S₁) * concatGen (listL k) PXJ (Y := YY) *
          (concatGen (listL k) PX (Y := JJ) ⊗ₖ (1 : Matrix (ListTupC M k × YY) (ListTupC M k × YY) ℂ)) := by
        rw [Matrix.mul_assoc (adjLeft _ _ _) (glueGColumn _ _ _ _ _ _ _), hG]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← hFG]; simp only [Matrix.mul_assoc]; rfl

/-- **(35a), the form of the gluing map**: `Θ = d R F G C`. -/
theorem gluing_eqColumn :
    gluingC M k r S₀ b b' S₁ =
      glueDColumn M k S₀ b b' S₁ * glueRColumn M k r S₀ b b' S₁ * glueFColumn M k r S₀ b b' S₁ * glueGColumn M k r S₀ b b' S₁ *
        glueConcatColumn M k S₀ b b' S₁ := by
  have hR : glueRColumn M k r S₀ b b' S₁ * glueRColumn M k r S₀ b b' S₁ = glueRColumn M k r S₀ b b' S₁ := by
    unfold glueRColumn returnProj
    have hp := pR_idemColumn M k r
    calc adjLeft (OF) (listL k) (placeOne (OF) (listL k) r charts.left.referenceClass) *
          adjRight (OF) (listL k) (glueCarrierColumn M S₀ b b' S₁) (placeOne (OF) (listL k) r charts.left.referenceClass) *
          (adjLeft (OF) (listL k) (placeOne (OF) (listL k) r charts.left.referenceClass) *
            adjRight (OF) (listL k) (glueCarrierColumn M S₀ b b' S₁) (placeOne (OF) (listL k) r charts.left.referenceClass))
        = adjLeft (OF) (listL k) (placeOne (OF) (listL k) r charts.left.referenceClass) *
            (adjRight (OF) (listL k) (glueCarrierColumn M S₀ b b' S₁) (placeOne (OF) (listL k) r charts.left.referenceClass) *
              adjLeft (OF) (listL k) (placeOne (OF) (listL k) r charts.left.referenceClass)) *
            adjRight (OF) (listL k) (glueCarrierColumn M S₀ b b' S₁) (placeOne (OF) (listL k) r charts.left.referenceClass) := by
          simp only [Matrix.mul_assoc]
      _ = adjLeft (OF) (listL k) (placeOne (OF) (listL k) r charts.left.referenceClass) *
            (adjLeft (OF) (listL k) (placeOne (OF) (listL k) r charts.left.referenceClass) *
              adjRight (OF) (listL k) (glueCarrierColumn M S₀ b b' S₁) (placeOne (OF) (listL k) r charts.left.referenceClass)) *
            adjRight (OF) (listL k) (glueCarrierColumn M S₀ b b' S₁) (placeOne (OF) (listL k) r charts.left.referenceClass) := by
          rw [adjLeft_adjRight_comm]
      _ = adjLeft (OF) (listL k) ((OF).frameProd (listL k) (placeOne (OF) (listL k) r charts.left.referenceClass)
              (placeOne (OF) (listL k) r charts.left.referenceClass)) *
            adjRight (OF) (listL k) (glueCarrierColumn M S₀ b b' S₁) ((OF).frameProd (listL k)
              (placeOne (OF) (listL k) r charts.left.referenceClass)
              (placeOne (OF) (listL k) r charts.left.referenceClass)) := by
          rw [adjLeft_mul, adjRight_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hp]
  calc gluingC M k r S₀ b b' S₁
      = returning (mirrorKindCharts M) (listL k) (placeOne (OF) (listL k) r charts.left.referenceClass)
          ((S₀ ++ [b]) ++ (b' :: S₁)) * glueDColumn M k S₀ b b' S₁ *
          (glueConcatColumn M k S₀ b b' S₁ * glueSourceCutColumn M k r S₀ b b' S₁) := by
        simp only [gluingC, glueDColumn, glueConcatColumn, glueSourceCutColumn]
        erw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
        simp only [returning, returnProj, Matrix.mul_assoc]
    _ = _ := by
        rw [glue_returning_dColumn, glue_cutsColumn]
        simp only [← Matrix.mul_assoc]
        rw [Matrix.mul_assoc (glueDColumn _ _ _ _ _ _) (glueRColumn _ _ _ _ _ _ _), hR]

/-- **(35a)**: the five identities of the pieces of the gluing map. -/
theorem glue35aColumn (hk : 0 < k) : Glue35aColumn M k r S₀ b b' S₁ :=
  ⟨glueConcat_coisoColumn M k S₀ b b' S₁, glue_cutsColumn M k r S₀ b b' S₁, glueConcat_gramColumn M k S₀ b b' S₁ hk,
    glue_returning_dColumn M k r S₀ b b' S₁, gluing_eqColumn M k r S₀ b b' S₁⟩

end Corner

end SymPlGH.Paper.Section15Steps
