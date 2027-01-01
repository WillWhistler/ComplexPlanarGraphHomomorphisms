module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegLamNatural
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedStrand
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The passage of the host through the full right leg at the cell (Section 15)

Lemma 15.17 (the right legs act on `Wᵛ`), Lemma 15.17 (the junction blocks commute with the
legs), Section 15 (what passes a copy).

The detector passage of the host is natural for the full right leg of the chart on the wire realization of the two
probes (`hostPass_natural_legFull`) and on the two probes (`hostPass_natural_legProbeFull`), through the scaled cut
state of the whole leg: the unexpanded equalities behind the naturality of the passed centre slices for the right legs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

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

open scoped Notation.ExtCY_2 Notation.LiftsY_2 Notation.LawY Notation.FamY_2 Notation.LObjY Notation.VacY Notation.ExtY
  Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.PassY Notation.EActY Notation.EDagY Notation.AWY
  Notation.UReal Notation.inclTF Notation.IY Notation.AlphY Notation.cSY Notation.PosEY Notation.PosLY Notation.BraidedY

/-- The raw probe chart is unchanged by the right cut by the position. -/
theorem rawProbe_cutR : Y.jHostChartL ≫ (ρ_ (cellW Y ⊗ cellWv Y)).inv ≫
    ((cellW Y ⊗ cellWv Y) ◁ cellPosAW Y) ≫ (ρ_ (cellW Y ⊗ cellWv Y)).hom = Y.jHostChartL := by
  have e : (IY) ≫ Y.jHostChartW = Y.jHostChartL := InducedCategory.hom_ext (Y.jHostChartL_eq).symm
  have hW := jHostChartW_cutR Y
  have hL : Y.jHostChartL ≫ (ρ_ (cellW Y ⊗ cellWv Y)).inv ≫ ((cellW Y ⊗ cellWv Y) ◁ cellPosAW Y) ≫
      (ρ_ (cellW Y ⊗ cellWv Y)).hom = Y.jHostChartL :=
    (congrArg (· ≫ _) e.symm).trans ((Category.assoc _ _ _).trans ((congrArg ((IY) ≫ ·) hW).trans e))
  exact hL

/-- The raw right leg of the probe chart is the chart with the pad unitors beside the wire,
    followed by the right action. -/
theorem legRawP_eq : Y.cellLegRW Y.jHostChartL =
    (wireListWord Y [true] ◁ (Y.jHostChartL ≫ cellPadUnitors Y)) ≫ cellRightActD Y := by
  have hcut := Chains.legR_out_absorb _ (cellCapWvW Y) (cellPosAW Y) (Y.rawProbe_cutR) (cellPosR Y)
    (cellPosR_eq_ract Y)
  have hp := Chains.act_of_pad (ρ_ (cellWv Y)) (cellPadUnitors Y) (cellRightActD Y) (cellRightCap Y)
    Y.jHostChartL (cellPad_rightActD Y)
  exact (congrArg (fun t => ((ρ_ (cellWv Y)).hom ▷ Y.probeWord) ≫ t ≫ (ρ_ (cellWv Y)).inv) hcut).trans hp.symm


/-- The raw right leg of the probe chart applied to the state is `cS` times the position followed
    by the state of the wire word. -/
theorem legRawP_state : (AlphY).rstate (wireListWord Y [true] ⊗ Y.probeWord) ≫
    (Y.cellLegRW Y.jHostChartL).hom = ((cSY) • (PosEY)) ≫ (AlphY).rstate (wireListWord Y [true]) := by
  have hc : (AlphY).rstate Y.probeWord ≫ (Y.jHostChartL ≫ cellPadUnitors Y).hom =
      (hostLetterUnit (Y := Y) ≫ Y.jHostChartL).hom ≫ (cellPadUnitors Y).hom := by
    change (AlphY).rstate Y.probeWord ≫ (Y.jHostChartL.hom ≫ (cellPadUnitors Y).hom) = _
    exact (Category.assoc (hostLetterUnit (Y := Y)).hom Y.jHostChartL.hom (cellPadUnitors Y).hom).symm
  have hc2 := hc.trans ((congrArg (· ≫ (cellPadUnitors Y).hom) (hostAnchor_ext Y)).trans (Linear.smul_comp ..))
  have hR := cellRightActD_read Y
  have hsn := ChainData.snake_Wd_adj (D := ExtCY)
  have k := Chains.state_capAct_cut ((EDagY).adjoint (ExtCY).cap) ((EDagY).adjoint (ExtCY).cup) hsn (PosEY)
    (posE_idem Y) (cellRightActD Y).hom hR ((AlphY).rstate (wireListWord Y [true]))
  have g := state_whiskerLeft_act _ _ _ _ _ _ _ hc2 k
  have eh := congrArg InducedCategory.Hom.hom Y.legRawP_eq
  exact (congrArg (fun t => (AlphY).rstate (wireListWord Y [true] ⊗ Y.probeWord) ≫ t) eh).trans g

/-- The raw right leg of the probe chart is supported on the position. -/
theorem legRawP_support : (Y.cellLegRW Y.jHostChartL).hom ≫ ract (PosEY) _ =
    (Y.cellLegRW Y.jHostChartL).hom :=
  ract_unitor_absorb (PosEY) (posE_idem Y) _ _ _ _ _

/-- The raw right leg of the probe chart is natural for the strand passages. -/
theorem strand_natural_legRawP (x : Bool) :
    (blockWord Y x ◁ Y.cellLegRW Y.jHostChartL) ≫ (PassY).pass x (wireListWord Y [true]) =
      (PassY).pass x (wireListWord Y [true] ⊗ Y.probeWord) ≫
        (Y.cellLegRW Y.jHostChartL ▷ blockWord Y x) := by
  have hgL : Y.jHostChartL.hom ∈ (EActY).actual :=
    jHostChartL_actual Y
  have hA : (Y.cellLegRW Y.jHostChartL).hom ∈ (EActY).actual :=
    (EActY).comp_mem ((EActY).whiskerRight_mem _ ((EActY).rightUnitor_mem _))
      ((EActY).comp_mem (cellLegR_actual Y hgL) (actual_rightUnitorInv (EActY) _))
  have hact := Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) hA
  have h := (AlphY).natural_of_scaledCutState ((FamY).law x) ((FamY).rule x) ((FamY).states x)
    (Y.cellLegRW Y.jHostChartL).hom (cSY) (chartScale_ne Y) (PosLY x) Y.legRawP_state
    Y.legRawP_support hact
  exact InducedCategory.hom_ext h

/-- The raw right leg of the host chart is the adjoint inclusion beside the wire followed by the
    raw right leg of the probe chart. -/
theorem legRaw_eq : Y.cellLegRW Y.jHostChartW =
    (wireListWord Y [true] ◁ (AWY).adjoint (IY)) ≫ Y.cellLegRW Y.jHostChartL := by
  have hL : Y.jHostChartW = (AWY).adjoint (IY) ≫ Y.jHostChartL :=
    InducedCategory.hom_ext Y.jHostChartW_eq
  have e := congrArg (fun t => ((ρ_ (cellWv Y)).hom ▷ (Y.jRealWord ⊗ Y.jRealWord)) ≫ t ≫ (ρ_ (cellWv Y)).inv)
    ((congrArg (cellLegR Y) hL).trans (cellLegR_comp ((AWY).adjoint (IY)) Y.jHostChartL))
  exact e.trans (whisker_exchange_front _ _ _ _)

/-- The raw right leg of the probe chart is natural for the strand passage at `x`. -/
theorem natX_legRawP (x : Bool) :
    (Chains.StrandPassages.X (PassY) x).Natural (Y.cellLegRW Y.jHostChartL) :=
  Y.strand_natural_legRawP x


/-- The composite raw right leg is natural for the strand passage at `x`. -/
theorem natX_legRaw_comp (x : Bool) : (Chains.StrandPassages.X (PassY) x).Natural
    ((wireListWord Y [true] ◁ (AWY).adjoint (IY)) ≫ Y.cellLegRW Y.jHostChartL) :=
  DetectorPassage.natural_comp (DetectorPassage.natural_whiskerLeft _ (Y.natX_probeIncl x)) (Y.natX_legRawP x)


/-- The raw right leg of the host chart is natural for the strand passages. -/
theorem strand_natural_legRaw (x : Bool) :
    (Chains.StrandPassages.X (PassY) x).Natural (Y.cellLegRW Y.jHostChartW) :=
  (congrArg (fun t => (Chains.StrandPassages.X (PassY) x).Natural t) Y.legRaw_eq).mpr (Y.natX_legRaw_comp x)

/-- The full right leg of the host chart is natural for the strand passages. -/
theorem strand_natural_cellLegRFull (x : Bool) :
    (Chains.StrandPassages.X (PassY) x).Natural (cellLegR Y Y.jHostChartW) := by
  refine (congrArg (fun t => (Chains.StrandPassages.X (PassY) x).Natural t)
    (cellLegR_eq_W Y Y.jHostChartW)).mpr ?_
  exact DetectorPassage.natural_comp
    (DetectorPassage.natural_whiskerRight (DetectorPassage.natural_rightUnitor_inv _) _)
    (DetectorPassage.natural_comp (strand_natural_legRaw Y x) (DetectorPassage.natural_rightUnitor _))

/-- The full right leg of the host chart is natural for the host passage. -/
theorem hostPass_natural_legFull : (BraidedY).hostDetector.Natural (cellLegR Y Y.jHostChartW) :=
  (BraidedY).hostDetector_natural fun p => strand_natural_cellLegRFull Y p

end RNatCell
end SymPlGH.Evaluation.Odd.Record
