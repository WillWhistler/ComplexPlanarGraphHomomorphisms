module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsActDef
public import SymPlGH.Evaluation.Odd.Record.Cell.CellActRead
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegLMul
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegRMul
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartLam
public import SymPlGH.Evaluation.Odd.Chains.ModuleCross
public import SymPlGH.Evaluation.Odd.Chains.ChartLegMul
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The right leg of a chart crosses the right actions of the blocks when the charts cross (Lemma 15.17)

Lemma 15.17 (the right leg of `J` acts by the right action on `Sᵛ`), Lemma 15.17 (a vacuum acts
by its right action), Lemma 15.17 (the crossed law of the vacuum with `Λχ`).

At the cell (`RNatCell`), the right action of `W Wᵛ` on `Wᵛ` through the cap (`cellRightCap`) is a module of the
product of `W Wᵛ` through the cap (`cellPairMul`). When the right leg of a chart `χ : H → W Wᵛ`
absorbs the position on its output, the right action of every block on `d` is the action through the cap of a chart
`ψ_b : D_b → W Wᵛ` moved by the unitor, and `(ψ_b ⊗ χ) m = p_b (χ ⊗ ψ_b) m` with `p_b` the passage of the vacuum strand
of the block over `H`, the leg crosses the right actions of the blocks (`legsCrossBlocks_of_chartCross`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.VacY Notation.ExtY Notation.LiftsY_2 Notation.URealY_2
  Notation.FixY_2 Notation.HutY_2 Notation.PassY

/-- **The right action of `W Wᵛ` on `Wᵛ` through the cap.** -/
abbrev cellRightCap : cellWv Y ⊗ (cellW Y ⊗ cellWv Y) ⟶ cellWv Y :=
  (α_ (cellWv Y) (cellW Y) (cellWv Y)).inv ≫ (cellCapWvW Y ▷ cellWv Y) ≫ (λ_ (cellWv Y)).hom

/-- **The product of `W Wᵛ` through the cap.** -/
abbrev cellPairMul : (cellW Y ⊗ cellWv Y) ⊗ (cellW Y ⊗ cellWv Y) ⟶ cellW Y ⊗ cellWv Y :=
  (α_ (cellW Y) (cellWv Y) (cellW Y ⊗ cellWv Y)).hom ≫ (cellW Y ◁ (α_ (cellWv Y) (cellW Y) (cellWv Y)).inv) ≫
    (cellW Y ◁ (cellCapWvW Y ▷ cellWv Y)) ≫ (cellW Y ◁ (λ_ (cellWv Y)).hom)

/-- **The chart of a block into `W Wᵛ`** before the unitors of the one-letter words. -/
def cellChartCore : (b : Bool) → blockWord Y b ⟶ cellW Y ⊗ cellWv Y
  | true => (ρ_ (blockWord Y true)).inv ≫ (blockWord Y true ◁ cellUnitWord Y false) ≫
      (cellLiftIncl Y true ⊗ₘ cellLiftIncl Y false) ≫ Y.jHostChartL
  | false => (λ_ (blockWord Y false)).inv ≫ (cellUnitWord Y true ▷ blockWord Y false) ≫
      (cellLiftIncl Y true ⊗ₘ cellLiftIncl Y false) ≫ Y.jHostChartL

/-- The chart of a block is its core followed by the pad unitors. -/
theorem cellChart_eq_core (b : Bool) : cellChart Y b = cellChartCore Y b ≫ cellPadUnitors Y := by
  cases b <;> simp only [cellChart, cellChartCore, Category.assoc]

/-- **The right action of the middle pair on `d`, after the unitors of the one-letter words**, is the right action
through the cap moved by the unitor. -/
theorem cellPad_rightActD : (wireListWord Y [true] ◁ cellPadUnitors Y) ≫ cellRightActD Y =
    ((ρ_ (cellWv Y)).hom ▷ (cellW Y ⊗ cellWv Y)) ≫ cellRightCap Y ≫ (ρ_ (cellWv Y)).inv :=
  InducedCategory.hom_ext (cellRightActD_read Y)

/-- **The right action of a block on `d` is the action through the cap of its chart**, moved by the unitor. -/
theorem cellActD_eq_cap (b : Bool) : cellActD Y b =
    ((ρ_ (cellWv Y)).hom ▷ blockWord Y b) ≫ ((cellWv Y ◁ cellChartCore Y b) ≫ cellRightCap Y) ≫
      (ρ_ (cellWv Y)).inv := by
  have h := Chains.act_of_pad (ρ_ (cellWv Y)) (cellPadUnitors Y) (cellRightActD Y) (cellRightCap Y)
    (cellChartCore Y b) (cellPad_rightActD Y)
  exact (congrArg (fun t => (wireListWord Y [true] ◁ t) ≫ cellRightActD Y) (cellChart_eq_core Y b)).trans h

variable {Y}

/-- **The right leg of a chart crosses the right actions of the blocks when the charts cross**
(Lemma 15.17): the leg absorbs the position on its output, the right action of every block on `d` is the action through
the cap of a chart `ψ_b` moved by the unitor, and `(ψ_b ⊗ χ) m = p_b (χ ⊗ ψ_b) m`. -/
theorem legsCrossBlocks_of_chartCross {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y)
    (hcut : (cellWv Y ◁ χ) ≫ (α_ (cellWv Y) (cellW Y) (cellWv Y)).inv ≫ (cellCapWvW Y ▷ cellWv Y) ≫
      (λ_ (cellWv Y)).hom ≫ cellPosR Y = (cellWv Y ◁ χ) ≫ cellRightCap Y)
    (ψ : ∀ b, blockWord Y b ⟶ cellW Y ⊗ cellWv Y)
    (hact : ∀ b, cellActD Y b =
      ((ρ_ (cellWv Y)).hom ▷ blockWord Y b) ≫ ((cellWv Y ◁ ψ b) ≫ cellRightCap Y) ≫ (ρ_ (cellWv Y)).inv)
    (hc : ∀ b, (ψ b ⊗ₘ χ) ≫ cellPairMul Y = (PassY).pass b H ≫ (χ ⊗ₘ ψ b) ≫ cellPairMul Y) :
    Y.LegsCrossBlocks χ := by
  intro b
  have h := Chains.rightCap_cross (cellCapWvW Y) (cellPosR Y) χ (ψ b) ((PassY).pass b H) (cellActD Y b) hcut (hact b)
    (hc b)
  exact h

variable (Y) in
/-- **The right leg of the chart of the host letters through `Λ` absorbs the position on its output**: the chart on
the wire twin is cut on the right by the position (`jHostChartW_cutR`). -/
theorem jHostChartLam_legCut : (cellWv Y ◁ Y.jHostChartLam) ≫ (α_ (cellWv Y) (cellW Y) (cellWv Y)).inv ≫
    (cellCapWvW Y ▷ cellWv Y) ≫ (λ_ (cellWv Y)).hom ≫ cellPosR Y = (cellWv Y ◁ Y.jHostChartLam) ≫ cellRightCap Y := by
  have hχ : Y.jHostChartLam ≫ (ρ_ (cellW Y ⊗ cellWv Y)).inv ≫ ((cellW Y ⊗ cellWv Y) ◁ cellPosAW Y) ≫
      (ρ_ (cellW Y ⊗ cellWv Y)).hom = Y.jHostChartLam :=
    (Category.assoc _ _ _).trans (congrArg (Y.cellLamH ≫ ·) (jHostChartW_cutR Y))
  exact Chains.legR_out_absorb _ (cellCapWvW Y) (cellPosAW Y) hχ (cellPosR Y) (cellPosR_eq_ract Y)

/-- **The crossed law of the charts at the chart of the host letters through `Λ`** (Lemma 15.17): the
chart of every block and the chart through `Λ` cross in `W Wᵛ` through the passage of the vacuum strand of the block
over the wire twin. -/
def CellChartLamCross : Prop :=
  ∀ b, (cellChartCore Y b ⊗ₘ Y.jHostChartLam) ≫ cellPairMul Y =
    (PassY).pass b (Y.jRealWord ⊗ Y.jRealWord) ≫ (Y.jHostChartLam ⊗ₘ cellChartCore Y b) ≫ cellPairMul Y

variable (Y) in
/-- **The right leg of the chart through `Λ` crosses the right actions of the blocks** (Lemma 15.17) when
the charts cross (`CellChartLamCross`). -/
theorem legsCrossBlocks_jHostChartLam (hc : Y.CellChartLamCross) : Y.LegsCrossBlocks Y.jHostChartLam :=
  legsCrossBlocks_of_chartCross Y.jHostChartLam (jHostChartLam_legCut Y) (cellChartCore Y) (cellActD_eq_cap Y) hc

end RNatCell

end SymPlGH.Evaluation.Odd.Record
