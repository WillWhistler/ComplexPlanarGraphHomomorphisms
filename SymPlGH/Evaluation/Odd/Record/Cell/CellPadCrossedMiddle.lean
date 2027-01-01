module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLambdaCrossed
public import SymPlGH.Evaluation.Odd.Structure.ChartPadActions
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartMul
public import SymPlGH.Evaluation.Odd.Chains.EndPairMid
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLambdaCrossedRight
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadCrossed
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The crossed law of the cell in the middle of the pad pair `Sᵛ ⊗ S` (Lemma 15.17)

Lemma 15.17 (the two `C` legs act by the right action on `Sᵛ` and the left action on `S`,
the pair inserted between a dual and a direct wire).

At the cell (`RNatCell`), for any fine cut:

* `padCrossedOpen_left`: **the crossed law of the cell on `S`**: the legs read through the chart `χ` of the host
  letters, acting on `S` by the left action of the cut endomorphism algebra and cut by `Λ`, before the vacuum read
  through `χ`, equal the passage `(C ◁ Λ) Vp` followed by the vacuum acting before the legs (`cellPad_crossedOpen`);
* `padCrossedOpen_middle`: **the two-sided law on `Sᵛ ⊗ S`**: the mirrored law on `Sᵛ` with the passage `(Λ ▷ C) Vp†`
  (`padCrossedOpen_right_cut`) and the law on `S` with `(C ◁ Λ) Vp`, side by side (`crossedOpen_middle`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record.RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.AY Notation.ExtCY_2 Notation.ShcY_ActcY Notation.EvY Notation.VpY Notation.LamY Notation.RCoY
  Notation.CrossEY Notation.MuCY Notation.CoY Notation.EDagCY_2

set_option hygiene false in
local notation "OLY" => (Y.jHostChart ▷ (AY).M) ≫ (AY).leftAct

set_option hygiene false in
local notation "ALY" => (((EvY).hom ≫ Y.jHostChart) ▷ (AY).M) ≫ (AY).leftAct

set_option hygiene false in
local notation "ORY" => ((AY).Md ◁ Y.jHostChart) ≫ (AY).rightAct

set_option hygiene false in
local notation "ARY" => ((AY).Md ◁ ((EvY).hom ≫ Y.jHostChart)) ≫ (AY).rightAct

set_option hygiene false in
local notation "MRY" => ((LamY).hom ▷ (RCoY)) ≫ ((EDagCY).adjoint (VpY)).hom

set_option hygiene false in
local notation "MLY" => ((RCoY) ◁ (LamY).hom) ≫ (VpY).hom

/-- **The crossed law of the cell on `S`** (Lemma 15.17): the legs read through the chart `χ`, acting on
`S` by the left action and cut by `Λ`, before the vacuum read through `χ`, equal the passage `(C ◁ Λ) Vp` followed by
the vacuum acting before the legs; for any fine cut. -/
theorem padCrossedOpen_left (c : Fine.FineCut Y.d.conjMirror)
    (hv : CellJVacReads Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer) :
    ((RCoY) ◁ (((LamY).hom ▷ (AY).M) ≫ (OLY))) ≫ (ALY) =
      (α_ (RCoY) (RCoY) (AY).M).inv ≫ ((MLY) ▷ (AY).M) ≫ (α_ (RCoY) (RCoY) (AY).M).hom ≫ ((RCoY) ◁ (ALY)) ≫
        (OLY) :=
  cellPad_crossedOpen Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos c hv
    Y.jHostChart Y.jHostChart_mul (AY).leftAct_mul

end SymPlGH.Evaluation.Odd.Record.RNatCell
