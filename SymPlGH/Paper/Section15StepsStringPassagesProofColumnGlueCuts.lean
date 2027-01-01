module

public import SymPlGH.Paper.Section15StepsStringPassagesProofGlueCuts
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnGlue
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnCutRows
/-!
# Section 15.11, Lemma 15.38 (7f) on the other side: the cuts of the glued string are commuting projections

The two sides exchanged (Lemma 15.39): at the place `p = γ_𝔩(e_{rsup})` of the lists `listL k`, on `𝒩 ⊗ S 𝒥' S'`
for mirror strings `S`, `S'` and the transfer wire `𝒥' = (A' A')^p`, the cut `R = l(p) r(p)` of the string and the cuts
`F`, `G` at the two junctions are commuting Hermitian projections, and so is the cut `P` of the source of
`Θ_{S,S'}` (the point flips of `O_L` at `rsup`).

* `glueF_slotFormColumn`, `glueG_slotFormColumn`, `glueR_eqColumn`: the cuts as sums over the slot points;
* `glueF_hermColumn`, …, `glueR_glueGColumn`: their laws.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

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

set_option quotPrecheck false
local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "NN" => (outerCodeFamily _ _ M.hL M.hR).Tup (listL k)
local notation "XX" => strType q (S₀ ++ [b])
local notation "YY" => strType q (b' :: S₁)
local notation "JJ" => Fin q × Fin q
local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass
local notation "PX" => (mirrorKindCharts M).strCarrier (S₀ ++ [b])
local notation "PXJ" => ((mirrorKindCharts M).strCarrier (S₀ ++ [b])).tensor (M.AR.tensor M.AR)
local notation "PXJY" => (((mirrorKindCharts M).strCarrier (S₀ ++ [b])).tensor (M.AR.tensor M.AR)).tensor
  ((mirrorKindCharts M).strCarrier (b' :: S₁))

theorem glueF_slotFormColumn :
    glueFColumn M k r S₀ b b' S₁ = slotForm (listL k) r fun c =>
      (passageBlock ((PX).pass false) charts.left.referenceClass c ⊗ₖ (1 : Matrix JJ JJ ℂ)) ⊗ₖ
        (1 : Matrix YY YY ℂ) := by
  ext ⟨t, ⟨x, j⟩, y⟩ ⟨t', ⟨x', j'⟩, y'⟩
  rw [slotForm_apply, glueFColumn, Matrix.of_apply]
  erw [adjRight_slotForm]
  rw [slotForm_apply, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_assoc]

theorem glueG_slotFormColumn :
    glueGColumn M k r S₀ b b' S₁ = slotForm (listL k) r fun c =>
      passageBlock ((PXJ).pass false) charts.left.referenceClass c ⊗ₖ (1 : Matrix YY YY ℂ) := by
  ext ⟨t, xj, y⟩ ⟨t', xj', y'⟩
  rw [slotForm_apply, glueGColumn, Matrix.of_apply]
  erw [adjRight_slotForm]
  rw [slotForm_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_assoc]

theorem glueR_eqColumn :
    glueRColumn M k r S₀ b b' S₁ = (listLeft (OF) (listL k) pR ⊗ₖ (1 : Matrix ((XX × JJ) × YY) ((XX × JJ) × YY) ℂ)) *
      slotForm (listL k) r fun c => passageBlock ((PXJY).pass false) charts.left.referenceClass c := by
  rw [glueRColumn, returnProj]
  erw [adjRight_slotForm]

theorem glueF_hermColumn : (glueFColumn M k r S₀ b b' S₁)ᴴ = glueFColumn M k r S₀ b b' S₁ := by
  have h := adjRight_placeOne_herm (listL k) r charts.left.referenceClass PX M.flipsL
  ext z w
  have e := congrFun (congrFun h (z.1, z.2.1.1)) (w.1, w.2.1.1)
  rw [Matrix.conjTranspose_apply] at e
  simp only [glueFColumn, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', ← e]
  by_cases h1 : z.2.1.2 = w.2.1.2 <;> by_cases h2 : z.2.2 = w.2.2 <;>
    simp [h1, h2, eq_comm]

theorem glueG_hermColumn : (glueGColumn M k r S₀ b b' S₁)ᴴ = glueGColumn M k r S₀ b b' S₁ := by
  have h := adjRight_placeOne_herm (listL k) r charts.left.referenceClass PXJ M.flipsL
  ext z w
  have e := congrFun (congrFun h (z.1, z.2.1)) (w.1, w.2.1)
  rw [Matrix.conjTranspose_apply] at e
  simp only [glueGColumn, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', ← e]
  by_cases h2 : z.2.2 = w.2.2 <;> simp [h2, eq_comm]

theorem glueR_hermColumn : (glueRColumn M k r S₀ b b' S₁)ᴴ = glueRColumn M k r S₀ b b' S₁ := by
  unfold glueRColumn
  exact returnProj_placeOne_herm (F := OF) (listL k) r charts.left.referenceClass _ M.flipsL

theorem returning_placeOne_hermColumn (T : List Bool) :
    (returning (mirrorKindCharts M) (listL k) pR T)ᴴ = returning (mirrorKindCharts M) (listL k) pR T := by
  unfold returning
  exact returnProj_placeOne_herm (F := OF) (listL k) r charts.left.referenceClass _ M.flipsL

theorem transferProj_hermColumn : (transferProjC M k r)ᴴ = transferProjC M k r := by
  unfold transferProjC
  exact returnProj_placeOne_herm (F := OF) (listL k) r charts.left.referenceClass _ M.flipsL

theorem glueSourceCut_hermColumn : (glueSourceCutColumn M k r S₀ b b' S₁)ᴴ = glueSourceCutColumn M k r S₀ b b' S₁ := by
  rw [glueSourceCutColumn, conjTranspose_kronecker, conjTranspose_kronecker, returning_placeOne_hermColumn, returning_placeOne_hermColumn,
    transferProj_hermColumn]

theorem glueF_idemColumn : glueFColumn M k r S₀ b b' S₁ * glueFColumn M k r S₀ b b' S₁ = glueFColumn M k r S₀ b b' S₁ := by
  rw [glueF_slotFormColumn]
  exact slot_cutF_idem (F := OF) (listL k) r charts.left.referenceClass PX

theorem glueG_idemColumn : glueGColumn M k r S₀ b b' S₁ * glueGColumn M k r S₀ b b' S₁ = glueGColumn M k r S₀ b b' S₁ := by
  rw [glueG_slotFormColumn]
  exact slot_cutG_idem (F := OF) (listL k) r charts.left.referenceClass PXJ

theorem glueF_glueGColumn : glueFColumn M k r S₀ b b' S₁ * glueGColumn M k r S₀ b b' S₁ =
    glueGColumn M k r S₀ b b' S₁ * glueFColumn M k r S₀ b b' S₁ := by
  rw [glueF_slotFormColumn, glueG_slotFormColumn]
  exact slot_cutF_cutG (F := OF) (listL k) r charts.left.referenceClass PX (M.AR.tensor M.AR)

theorem glueR_glueFColumn : glueRColumn M k r S₀ b b' S₁ * glueFColumn M k r S₀ b b' S₁ =
    glueFColumn M k r S₀ b b' S₁ * glueRColumn M k r S₀ b b' S₁ := by
  rw [glueR_eqColumn, glueF_slotFormColumn]
  exact listLeft_slot_comm (F := OF) (listL k) r pR _ _
    (slot_cutR_cutF (F := OF) (listL k) r charts.left.referenceClass PX (M.AR.tensor M.AR)
      ((mirrorKindCharts M).strCarrier (b' :: S₁)))

theorem glueR_glueGColumn : glueRColumn M k r S₀ b b' S₁ * glueGColumn M k r S₀ b b' S₁ =
    glueGColumn M k r S₀ b b' S₁ * glueRColumn M k r S₀ b b' S₁ := by
  rw [glueR_eqColumn, glueG_slotFormColumn]
  exact listLeft_slot_comm (F := OF) (listL k) r pR _ _
    (slot_cutR_cutG (F := OF) (listL k) r charts.left.referenceClass PX (M.AR.tensor M.AR)
      ((mirrorKindCharts M).strCarrier (b' :: S₁)))

end Corner

end SymPlGH.Paper.Section15Steps
