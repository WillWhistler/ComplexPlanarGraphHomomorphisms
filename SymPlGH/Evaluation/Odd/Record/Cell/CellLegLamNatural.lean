module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartLamCrossOf
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartConjLift
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPosELiftCommutes
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartLeftAct
public import SymPlGH.Evaluation.Odd.Chains.StateCapAct
public import SymPlGH.Evaluation.Odd.Chains.WireHostCForm
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RealizedScaledCut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedLegComm
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The strands of the vacuum lifts are natural for the right leg of the chart through `Λ` (Lemmas 15.16 and 15.17)

Lemma 15.16 (the anchor rule on the block of a position), Lemmas 15.16 and 15.17 (the right leg of `J` acts by the
right action on `Sᵛ`), Lemma 15.17.

The right leg of the chart through `Λ` on the wire twin is `I^*` beside `d` followed by the right leg of the chart
`Λ χ_L` on the two probes. That leg is a right action of the probes on `d` through the cap, as the chart actions of the
blocks are: it carries the product state to the scale of the chart times the state of `d` cut by the position
(`legLamP_state`, `Λ` fixing the unit of the host), and it is supported on the cut at its output (`legLamP_support`).
The anchor rule at the position applies (`strand_natural_legLamP`), and `I^*` passes the strands
(`strand_natural_probeIncl`). Hence:

* `strand_natural_legLam`: **the strand of every vacuum lift is natural for the right leg of the chart through `Λ`**;
* `cellTurnD_legLam_comm`: **the turned action of every block on `d` commutes with that leg** (with
  `legsCrossBlocks_jHostChartLam_cell`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **A map ending with the right action of an idempotent position and the inverse right unitor is fixed by the right
action of the position on `X ⊗ 𝟙`.** -/
theorem ract_unitor_absorb {X P' : C} (z : 𝟙_ C ⟶ 𝟙_ C) (hz : z ≫ z = z) {A₀ A₁ A₂ A₃ : C}
    (k₀ : P' ⟶ A₀) (a : A₀ ⟶ A₁) (b : A₁ ⟶ A₂) (c : A₂ ⟶ A₃) (e : A₃ ⟶ X) :
    (k₀ ≫ (a ≫ b ≫ c ≫ e ≫ ract z X) ≫ (ρ_ X).inv) ≫ ract z (X ⊗ 𝟙_ C) =
      k₀ ≫ (a ≫ b ≫ c ≫ e ≫ ract z X) ≫ (ρ_ X).inv := by
  have key : (ρ_ X).inv ≫ ract z (X ⊗ 𝟙_ C) = ract z X ≫ (ρ_ X).inv := by
    simp only [ract]
    monoidal
  simp only [Category.assoc, key]
  rw [reassoc_of% (Chains.CornerCross.ract_idem z hz X)]

/-- **A state through an action after a map of the acting object**: if `σ_P g = c u` and the state of `d` beside `u`
goes through the action to `e σ_d`, then the product state goes through `(d ◁ g) A` to `(c e) σ_d`. -/
theorem state_whiskerLeft_act {Dw P M : C} (σd : 𝟙_ C ⟶ Dw) (σP : 𝟙_ C ⟶ P) (g : P ⟶ M) (A : Dw ⊗ M ⟶ Dw)
    (u : 𝟙_ C ⟶ M) (c : ℂ) (e : 𝟙_ C ⟶ 𝟙_ C) (hc : σP ≫ g = c • u)
    (hk : (λ_ (𝟙_ C)).inv ≫ (σd ⊗ₘ u) ≫ A = e ≫ σd) :
    ((λ_ (𝟙_ C)).inv ≫ (σd ⊗ₘ σP)) ≫ (Dw ◁ g) ≫ A = (c • e) ≫ σd := by
  have h1 : (σd ⊗ₘ σP) ≫ (Dw ◁ g) = σd ⊗ₘ (σP ≫ g) := by
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, Category.assoc,
      MonoidalCategory.whiskerLeft_comp]
  rw [Category.assoc, ← Category.assoc (σd ⊗ₘ σP), h1, hc, tensorHom_smul_state, Linear.smul_comp, Linear.comp_smul,
    hk, Linear.smul_comp]

/-- **A whisker on the right and a whisker on the left exchange in front of a map.** -/
theorem whisker_exchange_front {A A' B B' Z Z' : C} (r : A ⟶ A') (f : B ⟶ B') (L : A' ⊗ B' ⟶ Z)
    (M : Z ⟶ Z') : (r ▷ B) ≫ ((A' ◁ f) ≫ L) ≫ M = (A ◁ f) ≫ (r ▷ B') ≫ L ≫ M := by
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc]

end SymPlGH.Evaluation.Odd.Detectors

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Codes

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.QPY_2 Notation.CrossEY Notation.EDagCY Notation.JRgY Notation.etaY Notation.dltY
  Notation.muCY Notation.ShcY_ActcY Notation.RlY Notation.RCoY_2 Notation.dBY Notation.LiftsY_2 Notation.RvY
  Notation.VIY Notation.VpY Notation.VY Notation.LawY Notation.FamY_2 Notation.VCY_RwY Notation.wQP Notation.AY
  Notation.EvY Notation.LamY Notation.HvY Notation.EDagRY Notation.IncLY Notation.CabY Notation.CoW Notation.VacLY
  Notation.LObjY Notation.VacY Notation.ExtY Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.PassY
  Notation.EActY Notation.EDagY Notation.AWY Notation.UReal Notation.inclTF Notation.LamPY Notation.IY
  Notation.StrandY_2 Notation.AlphY Notation.WLY Notation.cSY SymPlGH.Evaluation.Odd.Record.Notation.padInclY
  Notation.PosEY Notation.PosLY

/-- **The chart on the probe letters through `Λ` is cut at the output by the right action of the position.** -/
theorem lamProbe_cutR : ((LamPY) ≫ Y.jHostChartL) ≫ (ρ_ (cellW Y ⊗ cellWv Y)).inv ≫
    ((cellW Y ⊗ cellWv Y) ◁ cellPosAW Y) ≫ (ρ_ (cellW Y ⊗ cellWv Y)).hom = (LamPY) ≫ Y.jHostChartL := by
  have e : (IY) ≫ Y.jHostChartW = Y.jHostChartL := InducedCategory.hom_ext (Y.jHostChartL_eq).symm
  have hW := jHostChartW_cutR Y
  have hL : Y.jHostChartL ≫ (ρ_ (cellW Y ⊗ cellWv Y)).inv ≫ ((cellW Y ⊗ cellWv Y) ◁ cellPosAW Y) ≫
      (ρ_ (cellW Y ⊗ cellWv Y)).hom = Y.jHostChartL :=
    (congrArg (· ≫ _) e.symm).trans ((Category.assoc _ _ _).trans ((congrArg ((IY) ≫ ·) hW).trans e))
  exact (Category.assoc _ _ _).trans (congrArg ((LamPY) ≫ ·) hL)

/-- **The right leg of the chart through `Λ` on the probes is the right action through the cap of `d`.** -/
theorem legLamP_eq : Y.cellLegRW ((LamPY) ≫ Y.jHostChartL) =
    (wireListWord Y [true] ◁ (((LamPY) ≫ Y.jHostChartL) ≫ cellPadUnitors Y)) ≫ cellRightActD Y := by
  have hcut := Chains.legR_out_absorb _ (cellCapWvW Y) (cellPosAW Y) (Y.lamProbe_cutR) (cellPosR Y)
    (cellPosR_eq_ract Y)
  have hp := Chains.act_of_pad (ρ_ (cellWv Y)) (cellPadUnitors Y) (cellRightActD Y) (cellRightCap Y)
    ((LamPY) ≫ Y.jHostChartL) (cellPad_rightActD Y)
  exact (congrArg (fun t => ((ρ_ (cellWv Y)).hom ▷ Y.probeWord) ≫ t ≫ (ρ_ (cellWv Y)).inv) hcut).trans hp.symm

/-- **The right leg of the chart through `Λ` on the probes carries the product state to the scale of the chart times
the state of `d` cut by the position** (Lemmas 15.16 and 15.17): `Λ` fixes the unit of the host, the chart carries the
unit to the scaled coevaluation cut by the position on both sides (`hostAnchor_ext`), and the cap contracts it with the
state of `d`. -/
theorem legLamP_state : (AlphY).rstate (wireListWord Y [true] ⊗ Y.probeWord) ≫
    (Y.cellLegRW ((LamPY) ≫ Y.jHostChartL)).hom = ((cSY) • (PosEY)) ≫ (AlphY).rstate (wireListWord Y [true]) := by
  refine Exists.elim Y.jCompInputs_cell fun c hc => Exists.elim hc fun n hn => Exists.elim hn fun h _ => ?_
  have hl : (AlphY).rstate Y.probeWord ≫ (LamY) = (hostLetterUnit (Y := Y)).hom := Y.cellLambda_unit c n h
  have hc : (AlphY).rstate Y.probeWord ≫ (((LamPY) ≫ Y.jHostChartL) ≫ cellPadUnitors Y).hom =
      (hostLetterUnit (Y := Y) ≫ Y.jHostChartL).hom ≫ (cellPadUnitors Y).hom := by
    change (AlphY).rstate Y.probeWord ≫ ((LamY) ≫ Y.jHostChartL.hom) ≫ (cellPadUnitors Y).hom = _
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (cellPadUnitors Y).hom)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Y.jHostChartL.hom) hl)))
  have hc2 := hc.trans ((congrArg (· ≫ (cellPadUnitors Y).hom) (hostAnchor_ext Y)).trans (Linear.smul_comp ..))
  have hR := cellRightActD_read Y
  have hsn := ChainData.snake_Wd_adj (D := ExtCY)
  have k := Chains.state_capAct_cut ((EDagY).adjoint (ExtCY).cap) ((EDagY).adjoint (ExtCY).cup) hsn (PosEY)
    (posE_idem Y) (cellRightActD Y).hom hR ((AlphY).rstate (wireListWord Y [true]))
  have g := state_whiskerLeft_act _ _ _ _ _ _ _ hc2 k
  have eh := congrArg InducedCategory.Hom.hom Y.legLamP_eq
  exact (congrArg (fun t => (AlphY).rstate (wireListWord Y [true] ⊗ Y.probeWord) ≫ t) eh).trans g

/-- **The right leg of the chart through `Λ` on the probes is supported on the cut by the position at its output.** -/
theorem legLamP_support : (Y.cellLegRW ((LamPY) ≫ Y.jHostChartL)).hom ≫ ract (PosEY) _ =
    (Y.cellLegRW ((LamPY) ≫ Y.jHostChartL)).hom :=
  ract_unitor_absorb (PosEY) (posE_idem Y) _ _ _ _ _

/-- **The strand of every vacuum lift is natural for the right leg of the chart through `Λ` on the probes**
(Lemma 15.16 on the block of the position of the cell). -/
theorem strand_natural_legLamP (x : Bool) :
    (blockWord Y x ◁ Y.cellLegRW ((LamPY) ≫ Y.jHostChartL)) ≫ (PassY).pass x (wireListWord Y [true]) =
      (PassY).pass x (wireListWord Y [true] ⊗ Y.probeWord) ≫
        (Y.cellLegRW ((LamPY) ≫ Y.jHostChartL) ▷ blockWord Y x) := by
  have hgL : ((LamPY) ≫ Y.jHostChartL).hom ∈ (EActY).actual :=
    (EActY).comp_mem (cellLambdaW_actual_Y Y) (jHostChartL_actual Y)
  have hA : (Y.cellLegRW ((LamPY) ≫ Y.jHostChartL)).hom ∈ (EActY).actual :=
    (EActY).comp_mem ((EActY).whiskerRight_mem _ ((EActY).rightUnitor_mem _))
      ((EActY).comp_mem (cellLegR_actual Y hgL) (actual_rightUnitorInv (EActY) _))
  have hact := Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) hA
  have h := (AlphY).natural_of_scaledCutState ((FamY).law x) ((FamY).rule x) ((FamY).states x)
    (Y.cellLegRW ((LamPY) ≫ Y.jHostChartL)).hom (cSY) (chartScale_ne Y) (PosLY x) Y.legLamP_state
    Y.legLamP_support hact
  exact InducedCategory.hom_ext h

/-- **The right leg of the chart through `Λ` is `I^*` beside `d` followed by the right leg on the probes.** -/
theorem legLam_eq : Y.cellLegRW Y.jHostChartLam =
    (wireListWord Y [true] ◁ (AWY).adjoint (IY)) ≫ Y.cellLegRW ((LamPY) ≫ Y.jHostChartL) := by
  have e := congrArg (fun t => ((ρ_ (cellWv Y)).hom ▷ (Y.jRealWord ⊗ Y.jRealWord)) ≫ t ≫ (ρ_ (cellWv Y)).inv)
    ((congrArg (cellLegR Y) Y.jHostChartLam_eq).trans (cellLegR_comp ((AWY).adjoint (IY)) ((LamPY) ≫ Y.jHostChartL)))
  exact e.trans (whisker_exchange_front _ _ _ _)

/-- The strand passes `I^*`, as a naturality of the detector of the strand. -/
theorem natX_probeIncl (x : Bool) : (Chains.StrandPassages.X (PassY) x).Natural ((AWY).adjoint (IY)) :=
  Y.strand_natural_probeIncl x

/-- The strand passes the right leg of the chart through `Λ` on the probes, as a naturality of the detector. -/
theorem natX_legLamP (x : Bool) :
    (Chains.StrandPassages.X (PassY) x).Natural (Y.cellLegRW ((LamPY) ≫ Y.jHostChartL)) :=
  Y.strand_natural_legLamP x

/-- The strand passes `I^*` beside `d` followed by the right leg on the probes. -/
theorem natX_legLam_comp (x : Bool) : (Chains.StrandPassages.X (PassY) x).Natural
    ((wireListWord Y [true] ◁ (AWY).adjoint (IY)) ≫ Y.cellLegRW ((LamPY) ≫ Y.jHostChartL)) :=
  DetectorPassage.natural_comp (DetectorPassage.natural_whiskerLeft _ (Y.natX_probeIncl x)) (Y.natX_legLamP x)

/-- **The strand of every vacuum lift is natural for the right leg of the chart of the host letters through `Λ`**
(Section 15): the hypothesis `hnat` of `cellTurnD_leftRightComm` at that leg. -/
theorem strand_natural_legLam (x : Bool) :
    (Chains.StrandPassages.X (PassY) x).Natural (Y.cellLegRW Y.jHostChartLam) :=
  (congrArg (fun t => (Chains.StrandPassages.X (PassY) x).Natural t) Y.legLam_eq).mpr (Y.natX_legLam_comp x)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
