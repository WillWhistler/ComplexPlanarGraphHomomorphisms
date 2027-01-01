module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSideRUCable
public import SymPlGH.Evaluation.Odd.Chains.CapActSmul
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostIotaIncl
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostChartPadMul
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsCrossOf
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegLMul
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegRMul
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedAction
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The left action of the host on `d` and the turned host action through the chart of the host (Lemma 15.17)

Lemma 15.17 (each block passes the letter by its half-passage and acts on the right by its
`C`-action; the vacuum inside the host), Lemma 15.16 (the passage of the host is the cable of its strands),
Lemma 15.17 (the chart of the two blocks; the turned host action).

* `RNatCell.chartCore_pair_eq`: **the passage of the first block through the second, the charts of the two blocks and
  the product of `W Wᵛ` through the cap are `c_S` times the chart of the host letters on the vacuum letters**
  (`cellPhi_eq_hostChartPad`, `cellHostIota_eq_incl`, the pad unitors cancelled);
* `RNatCell.rhoSide_eq`: **the passage of the first block through the second followed by the two right `C`-actions is
  `c_S` times the right action of the host through the chart of the host letters** (`Chains.act_pair_of_cap`);
* `RNatCell.cellSideRU_eq_hostTurn`: **the left action of the host on `d` is `c_S` times the turned host action**
  `hostTurn` (the host passes `Wᵛ`, then acts by the right leg of the uncut chart `hostChartU`), conjugated by the
  right unitor of `Wᵛ`: the cable passage through `d = Wᵛ ⊗ 𝟙` is the passage of the host detector through `Wᵛ`
  conjugated by the unitor (`DetectorPassage.pass_tensor_unit`), and the leg absorbs the position on its output since
  the chart is cut there (`jHostChartW_cutR`, `Chains.legR_out_absorb`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.cw
  Notation.VacY Notation.ExtY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.PassY
  Notation.StrandY_2 Notation.BWL_MPL

open scoped Notation.cSY Notation.CrossEY Notation.MuCY Notation.RN Notation.BraidedY Notation.κY Notation.mulY
  Notation.Mul₀Y_3 Notation.ιP Notation.MP

set_option maxHeartbeats 1600000

/-- The pad unitors are cancelled on the right. -/
theorem cancel_cellPadUnitors {H : Detectors.Alpha.AWords (LObjY)} {f g : H ⟶ cellW Y ⊗ cellWv Y}
    (h : f ≫ cellPadUnitors Y = g ≫ cellPadUnitors Y) : f = g := by
  have e : cellPadUnitors Y ≫ ((ρ_ (cellW Y)).hom ⊗ₘ (ρ_ (cellWv Y)).hom) = 𝟙 (cellW Y ⊗ cellWv Y) := by
    change ((ρ_ (cellW Y)).inv ⊗ₘ (ρ_ (cellWv Y)).inv) ≫ ((ρ_ (cellW Y)).hom ⊗ₘ (ρ_ (cellWv Y)).hom) = _
    rw [MonoidalCategory.tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.inv_hom_id, MonoidalCategory.id_tensorHom_id]
  calc f = f ≫ (cellPadUnitors Y ≫ ((ρ_ (cellW Y)).hom ⊗ₘ (ρ_ (cellWv Y)).hom)) := by rw [e, Category.comp_id]
    _ = (f ≫ cellPadUnitors Y) ≫ ((ρ_ (cellW Y)).hom ⊗ₘ (ρ_ (cellWv Y)).hom) := (Category.assoc _ _ _).symm
    _ = (g ≫ cellPadUnitors Y) ≫ ((ρ_ (cellW Y)).hom ⊗ₘ (ρ_ (cellWv Y)).hom) := by rw [h]
    _ = g := by rw [Category.assoc, e, Category.comp_id]

set_option maxHeartbeats 12000000 in
/-- **The two block charts through the passage and the product of `W Wᵛ` are `c_S` times the chart of the host
letters on the vacuum letters** (Lemma 15.17). -/
theorem chartCore_pair_eq :
    (StrandY true).pass (blockWord Y false) ≫ (cellChartCore Y false ⊗ₘ cellChartCore Y true) ≫ cellPairMul Y =
      (cSY) • ((ιP) ≫ Y.jHostChartL) := by
  apply cancel_cellPadUnitors Y
  have h1 := cellPhi_eq_hostChartPad Y
  rw [cellHostIota_eq_incl Y] at h1
  have hp := cellPairMid_padUnitors Y
  have ef := cellChart_eq_core Y false
  have et := cellChart_eq_core Y true
  have hc : (cellChartCore Y false ⊗ₘ cellChartCore Y true) ≫ (cellPadUnitors Y ⊗ₘ cellPadUnitors Y) =
      cellChart Y false ⊗ₘ cellChart Y true :=
    (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans (congrArg₂ (· ⊗ₘ ·) ef.symm et.symm)
  calc ((StrandY true).pass (blockWord Y false) ≫ (cellChartCore Y false ⊗ₘ cellChartCore Y true) ≫
        cellPairMul Y) ≫ cellPadUnitors Y
      = (StrandY true).pass (blockWord Y false) ≫ (cellChartCore Y false ⊗ₘ cellChartCore Y true) ≫
          (cellPairMul Y ≫ cellPadUnitors Y) := by simp only [Category.assoc]
    _ = (StrandY true).pass (blockWord Y false) ≫ (cellChartCore Y false ⊗ₘ cellChartCore Y true) ≫
          ((cellPadUnitors Y ⊗ₘ cellPadUnitors Y) ≫ cellPairMid Y) :=
        congrArg (fun z => (StrandY true).pass (blockWord Y false) ≫
          (cellChartCore Y false ⊗ₘ cellChartCore Y true) ≫ z) hp.symm
    _ = (StrandY true).pass (blockWord Y false) ≫ (((cellChartCore Y false ⊗ₘ cellChartCore Y true) ≫
          (cellPadUnitors Y ⊗ₘ cellPadUnitors Y)) ≫ cellPairMid Y) :=
        congrArg ((StrandY true).pass (blockWord Y false) ≫ ·) (Category.assoc _ _ _).symm
    _ = (StrandY true).pass (blockWord Y false) ≫ ((cellChart Y false ⊗ₘ cellChart Y true) ≫ cellPairMid Y) :=
        congrArg (fun z => (StrandY true).pass (blockWord Y false) ≫ (z ≫ cellPairMid Y)) hc
    _ = ((cSY) • ((ιP) ≫ Y.jHostChartL)) ≫ cellPadUnitors Y :=
        ((Category.assoc _ _ _).symm.trans h1).trans ((Linear.smul_comp _ _ _ _ _ _).trans
          ((congrArg ((cSY) • ·) (Category.assoc _ _ _).symm).trans (Linear.smul_comp _ _ _ _ _ _).symm))

set_option maxHeartbeats 12000000 in
/-- **The passage of the first block through the second and the two right `C`-actions are `c_S` times the right
action of the host through the chart of the host letters** (Lemma 15.17). -/
theorem rhoSide_eq :
    (wireListWord Y [true] ◁ (StrandY true).pass (blockWord Y false)) ≫
        (α_ (wireListWord Y [true]) (blockWord Y false) (blockWord Y true)).inv ≫
        (cellActD Y false ▷ blockWord Y true) ≫ cellActD Y true =
      (cSY) • (((ρ_ (cellWv Y)).hom ▷ (blockWord Y true ⊗ blockWord Y false)) ≫
        (cellWv Y ◁ ((ιP) ≫ Y.jHostChartL)) ≫ cellRightCap Y ≫ (ρ_ (cellWv Y)).inv) := by
  have h : (StrandY true).pass (blockWord Y false) ≫ (cellChartCore Y false ⊗ₘ cellChartCore Y true) ≫
      ((α_ (cellW Y) (cellWv Y) (cellW Y ⊗ cellWv Y)).hom ≫ (cellW Y ◁ (α_ (cellWv Y) (cellW Y) (cellWv Y)).inv) ≫
        (cellW Y ◁ (cellCapWvW Y ▷ cellWv Y)) ≫ (cellW Y ◁ (λ_ (cellWv Y)).hom)) =
      (cSY) • ((ιP) ≫ Y.jHostChartL) := chartCore_pair_eq Y
  set_option synthInstance.maxHeartbeats 400000 in
  exact Chains.capAct_pair_smul ((StrandY true).pass (blockWord Y false)) (cellChartCore Y false)
    (cellChartCore Y true) (cellCapWvW Y) (cellActD Y false) (cellActD Y true) (cellActD_eq_cap Y false)
    (cellActD_eq_cap Y true) ((ιP) ≫ Y.jHostChartL) (cSY) h

/-- **The chart of the host letters is cut at the output by the right action of the position.** -/
theorem jHostChartL_cutR : Y.jHostChartL ≫ (ρ_ (cellW Y ⊗ cellWv Y)).inv ≫
    ((cellW Y ⊗ cellWv Y) ◁ cellPosAW Y) ≫ (ρ_ (cellW Y ⊗ cellWv Y)).hom = Y.jHostChartL := by
  obtain ⟨I, hI⟩ : ∃ I, I ≫ Y.jHostChartW = Y.jHostChartL :=
    ⟨InducedCategory.homMk _, InducedCategory.hom_ext (jHostChartL_eq Y).symm⟩
  rw [← hI, Category.assoc, jHostChartW_cutR Y]

/-- **The right leg of the uncut chart of the host absorbs the position on its output.** -/
theorem legR_hostChartU_absorb : cellLegR Y (hostChartU Y) =
    (cellWv Y ◁ hostChartU Y) ≫ cellRightCap Y := by
  have hcut : hostChartU Y ≫ (ρ_ (cellW Y ⊗ cellWv Y)).inv ≫ ((cellW Y ⊗ cellWv Y) ◁ cellPosAW Y) ≫
      (ρ_ (cellW Y ⊗ cellWv Y)).hom = hostChartU Y := by
    simp only [hostChartU, Category.assoc]
    rw [jHostChartL_cutR Y]
  have h := Chains.legR_out_absorb (hostChartU Y) (cellCapWvW Y) (cellPosAW Y) hcut (cellPosR Y)
    (cellPosR_eq_ract Y)
  simp only [cellLegR, cellRightCap] at h ⊢
  exact h

variable (hcup : cupWire Y ∈ (EActY).actual)

set_option maxHeartbeats 12000000 in
include hcup in
/-- **The left action of the host on `d` is `c_S` times the turned host action**
(Lemmas 15.16 and 15.17): `cellSideRU = c_S ((H ◁ ρ) ≫ hostTurn ≫ ρ⁻¹)`, `ρ` the right unitor of `Wᵛ`. -/
theorem cellSideRU_eq_hostTurn :
    cellSideRU Y = (cSY) • (((blockWord Y true ⊗ blockWord Y false) ◁ (ρ_ (cellWv Y)).hom) ≫ hostTurn Y ≫
      (ρ_ (cellWv Y)).inv) := by
  have e2 : hostTurn Y = (BraidedY).hostDetector.pass (cellWv Y) ≫ ((cellWv Y ◁ hostChartU Y) ≫ cellRightCap Y) :=
    congrArg ((BraidedY).hostDetector.pass (cellWv Y) ≫ ·) (legR_hostChartU_absorb Y)
  set_option synthInstance.maxHeartbeats 400000 in
  exact Chains.turned_of_cable_smul (cellSideRU Y) ((BraidedY).hostDetector.pass (cellWv Y ⊗ 𝟙_ _))
    _ ((BraidedY).hostDetector.pass (cellWv Y)) (hostChartU Y) (cellRightCap Y) (hostTurn Y) (cSY)
    (cellSideRU_eq_cable Y hcup) (rhoSide_eq Y) (DetectorPassage.pass_tensor_unit (BraidedY).hostDetector (cellWv Y))
    e2

end RNatCell

end SymPlGH.Evaluation.Odd.Record
