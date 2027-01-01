module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadUnitNonempty
public import SymPlGH.Evaluation.Odd.Record.Cell.CellEndCutTrace
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJAlgebra

/-!
# The Gram of the comparison code at the fine cut of the cell

At the component `Y.jFineCut` of the fine opening of the cell, the product `ν` of the comparison code on the range
`J′` before the end cuts (`CutVacuumCentre.jMul`) has the Gram `ν^* ν = n J′`, with `n = Y.jCutLawInputsOf.n` the
number of the comparison code at the cell (`RNatCell.jFineCut_jGram`).

The Gram on the carriers of the cut range of the end cut through the passage is `ρ = n / |d_B k²|²`
(`RNatCell.jEndCut_carrierGram`). The end cut keeps the loops of the whole host, so the cut range is `J′`
(`jCutRangeW_endCutPass`), and the Gram on the carriers is the Gram at the cut (`FineCut.jGram_of_carrier`); and the scale `d_B k²` of `ν` turns `ρ` into `n`
(`RNatCell.jEndCut_hn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Symmetric SymPlGH.Decision.Spaces.Pair

attribute [local instance] StrandComponent.positionGroup

section Cut

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}
  {K : CutStrands R} {Cr : CutCrossingsCore K} (W : CutVacuumCentre Cr)

/-- **The cut range of the end cut through the passage at the scale `k² d_B` is the range `J′` before the end
cuts**: the end cut keeps the loop projection of the whole host. -/
theorem jCutRangeW_endCutPass :
    W.jCutRangeW (W.endCutPass ((W.k : ℂ) ^ 2 * (W.V.dB : ℂ))) = W.jUncutRange := by
  unfold CutVacuumCentre.jCutRangeW CutVacuumCentre.jUncutRange
  rw [← Category.assoc, tensorHom_comp_tensorHom, W.endCutPass_keeps_whole_loop]

/-- **The Gram of the product of the comparison code from the Gram of the product before scaling**: if the product
(2) between the range projections has the Gram `ρ J′`, the product `ν = d_B k² (J′ ⊗ J′)(2)J′` has the Gram
`(d_B k²)² ρ J′`. -/
theorem jMul_gram_of_raw {ρ : ℂ}
    (h : D.adjoint ((W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫ W.jUncutRange) ≫
      (W.jUncutRange ⊗ₘ W.jUncutRange) ≫ Cr.pairMulRaw ≫ W.jUncutRange = ρ • W.jUncutRange) :
    D.adjoint W.jMul ≫ W.jMul = (((W.V.dB : ℂ) * (W.k : ℂ) ^ 2) ^ 2 * ρ) • W.jUncutRange := by
  unfold CutVacuumCentre.jMul
  rw [LinearMap.map_smulₛₗ, Linear.smul_comp, Linear.comp_smul, smul_smul, h, smul_smul]
  congr 1
  simp only [map_mul, map_pow, Complex.conj_ofReal]
  ring

end Cut

namespace RNatCell

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- **The Gram of the product (2) before scaling at the fine cut of the cell is `ρ = n / |d_B k²|²`** on the range
`J′` before the end cuts, `n = Y.jCutLawInputsOf.n`. -/
theorem jFineCut_rawGram :
    (BalObj.monoidalDagger _).adjoint ((Y.jFineCut.vacuum.jUncutRange ⊗ₘ Y.jFineCut.vacuum.jUncutRange) ≫
        Y.jFineCut.crossings.pairMulRaw ≫ Y.jFineCut.vacuum.jUncutRange) ≫
      (Y.jFineCut.vacuum.jUncutRange ⊗ₘ Y.jFineCut.vacuum.jUncutRange) ≫ Y.jFineCut.crossings.pairMulRaw ≫
        Y.jFineCut.vacuum.jUncutRange = Y.jEndCutRho • Y.jFineCut.vacuum.jUncutRange := by
  have hc := Y.jEndCut_carrierGram Y.cellPadUnit_nonempty
  have hg := Y.jFineCut.opens_endCutPassW Y.jEndScale
  have hJ := jCutRangeW_endCutPass Y.jFineCut.vacuum
  have hcJ : Y.jFineCut.cJCutRangeW (Y.jFineCut.cEndCutPass Y.jEndScale) = Y.jFineCut.cJRange :=
    Opens.eq Y.jFineCut.r_pos (Y.jFineCut.opens_jCutRangeW hg) Y.jFineCut.opens_jUncutRange hJ
  rw [hcJ] at hc
  exact Y.jFineCut.jGram_of_carrier hc

/-- **The Gram of the product of the comparison code at the fine cut of the cell is the number of the comparison
code**: `ν^* ν = n J′` with `n = Y.jCutLawInputsOf.n`. -/
theorem jFineCut_jGram :
    (BalObj.monoidalDagger _).adjoint Y.jFineCut.vacuum.jMul ≫ Y.jFineCut.vacuum.jMul =
      (Y.jCutLawInputsOf.n : ℂ) • Y.jFineCut.vacuum.jUncutRange := by
  have h := jMul_gram_of_raw Y.jFineCut.vacuum (jFineCut_rawGram Y)
  exact h.trans (congrArg (fun z : ℂ => z • Y.jFineCut.vacuum.jUncutRange) (Y.jEndCut_hn Y.cellPadUnit_nonempty))

end RNatCell

end SymPlGH.Paper.Section15
