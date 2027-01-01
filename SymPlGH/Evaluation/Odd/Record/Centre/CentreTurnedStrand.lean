module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegLamNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The strands of the vacuum lifts are natural for the leg of the chart of the twisted vacuum (Lemmas 15.16 and 15.17)

Lemma 15.16 (the anchor rule on the block of a position), Lemma 15.17.

The right leg of the chart of the twisted vacuum (`hostChartU`) moved to `d` is the right action through the cap of
`d` (`legU_eq`); it carries the product state to the scale of the chart times the state of `d` cut by the position
(`legU_state`: the vacuum states pass the inclusions as the probe units, `hostAnchor_ext`), and it is supported on
the cut at its output (`legU_support`). The anchor rule gives **the naturality of every strand for the leg**
(`strand_natural_legU`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

/-- A right action conjugated by an isomorphism of the acted-on object and back. -/
theorem conj_cancel {C : Type*} [Category C] [MonoidalCategory C] {W W' H : C} (e : W' ≅ W) (r : W ⊗ H ⟶ W) :
    r = (e.inv ▷ H) ≫ ((e.hom ▷ H) ≫ r ≫ e.inv) ≫ e.hom := by
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, ← Category.assoc,
    ← MonoidalCategory.comp_whiskerRight, Iso.inv_hom_id, MonoidalCategory.id_whiskerRight, Category.id_comp]

end SymPlGH.Evaluation.Odd.Chains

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
  Notation.PosEY Notation.PosLY Notation.ιP Notation.BraidedY

/-- **The chart of the twisted vacuum is cut at the output by the right action of the position.** -/
theorem hostChartU_cutR : hostChartU Y ≫ (ρ_ (cellW Y ⊗ cellWv Y)).inv ≫
    ((cellW Y ⊗ cellWv Y) ◁ cellPosAW Y) ≫ (ρ_ (cellW Y ⊗ cellWv Y)).hom = hostChartU Y := by
  have e : (IY) ≫ Y.jHostChartW = Y.jHostChartL := InducedCategory.hom_ext (Y.jHostChartL_eq).symm
  have hW := jHostChartW_cutR Y
  have hL : Y.jHostChartL ≫ (ρ_ (cellW Y ⊗ cellWv Y)).inv ≫ ((cellW Y ⊗ cellWv Y) ◁ cellPosAW Y) ≫
      (ρ_ (cellW Y ⊗ cellWv Y)).hom = Y.jHostChartL :=
    (congrArg (· ≫ _) e.symm).trans ((Category.assoc _ _ _).trans ((congrArg ((IY) ≫ ·) hW).trans e))
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hL)

/-- **The right leg of the chart of the twisted vacuum, moved to `d`, is the right action through the cap of `d`.** -/
theorem legU_eq : Y.cellLegRW (hostChartU Y) =
    (wireListWord Y [true] ◁ (hostChartU Y ≫ cellPadUnitors Y)) ≫ cellRightActD Y := by
  have hcut := Chains.legR_out_absorb _ (cellCapWvW Y) (cellPosAW Y) (hostChartU_cutR Y) (cellPosR Y)
    (cellPosR_eq_ract Y)
  have hp := Chains.act_of_pad (ρ_ (cellWv Y)) (cellPadUnitors Y) (cellRightActD Y) (cellRightCap Y)
    (hostChartU Y) (cellPad_rightActD Y)
  exact (congrArg (fun t => ((ρ_ (cellWv Y)).hom ▷ (blockWord Y true ⊗ blockWord Y false)) ≫ t ≫
    (ρ_ (cellWv Y)).inv) hcut).trans hp.symm

/-- The vacuum states pass the inclusions of the vacuum letters as the units of the probes. -/
theorem hostIncl_state : (AlphY).rstate (blockWord Y true ⊗ blockWord Y false) ≫
    (ιP).hom = (hostLetterUnit (Y := Y)).hom := by
  have ht := ((VacY) true).state
  have hf := ((VacY) false).state
  change ((λ_ (𝟙_ _)).inv ≫ ((AlphY).rstate (blockWord Y true) ⊗ₘ (AlphY).rstate (blockWord Y false))) ≫
      (((VacY) true).ι ⊗ₘ ((VacY) false).ι) =
    (λ_ _).inv ≫ (((ExtCY).side true).probe.unit ⊗ₘ ((ExtCY).side false).probe.unit)
  exact (Category.assoc _ _ _).trans (congrArg ((λ_ (𝟙_ _)).inv ≫ ·)
    ((MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans (congrArg₂ (· ⊗ₘ ·) ht hf)))

/-- **The right leg of the chart of the twisted vacuum carries the product state to the scale of the chart times the
state of `d` cut by the position** (Lemmas 15.16 and 15.17). -/
theorem legU_state : (AlphY).rstate (wireListWord Y [true] ⊗ (blockWord Y true ⊗ blockWord Y false)) ≫
    (Y.cellLegRW (hostChartU Y)).hom = ((cSY) • (PosEY)) ≫ (AlphY).rstate (wireListWord Y [true]) := by
  have hc : (AlphY).rstate (blockWord Y true ⊗ blockWord Y false) ≫ (hostChartU Y ≫ cellPadUnitors Y).hom =
      (hostLetterUnit (Y := Y) ≫ Y.jHostChartL).hom ≫ (cellPadUnitors Y).hom := by
    change (AlphY).rstate (blockWord Y true ⊗ blockWord Y false) ≫
        ((ιP).hom ≫ Y.jHostChartL.hom) ≫ (cellPadUnitors Y).hom = _
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (cellPadUnitors Y).hom)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Y.jHostChartL.hom) (hostIncl_state Y))))
  have hc2 := hc.trans ((congrArg (· ≫ (cellPadUnitors Y).hom) (hostAnchor_ext Y)).trans (Linear.smul_comp ..))
  have hR := cellRightActD_read Y
  have hsn := ChainData.snake_Wd_adj (D := ExtCY)
  have k := Chains.state_capAct_cut ((EDagY).adjoint (ExtCY).cap) ((EDagY).adjoint (ExtCY).cup) hsn (PosEY)
    (posE_idem Y) (cellRightActD Y).hom hR ((AlphY).rstate (wireListWord Y [true]))
  have g := state_whiskerLeft_act _ _ _ _ _ _ _ hc2 k
  have eh := congrArg InducedCategory.Hom.hom (legU_eq Y)
  exact (congrArg (fun t => (AlphY).rstate (wireListWord Y [true] ⊗ (blockWord Y true ⊗ blockWord Y false)) ≫ t)
    eh).trans g

/-- **The right leg of the chart of the twisted vacuum is supported on the cut by the position at its output.** -/
theorem legU_support : (Y.cellLegRW (hostChartU Y)).hom ≫ ract (PosEY) _ = (Y.cellLegRW (hostChartU Y)).hom :=
  ract_unitor_absorb (PosEY) (posE_idem Y) _ _ _ _ _

/-- **The strand of every vacuum lift is natural for the right leg of the chart of the twisted vacuum**
(Lemma 15.16 on the block of the position of the cell). -/
theorem strand_natural_legU (x : Bool) :
    (blockWord Y x ◁ Y.cellLegRW (hostChartU Y)) ≫ (PassY).pass x (wireListWord Y [true]) =
      (PassY).pass x (wireListWord Y [true] ⊗ (blockWord Y true ⊗ blockWord Y false)) ≫
        (Y.cellLegRW (hostChartU Y) ▷ blockWord Y x) := by
  have hA : (Y.cellLegRW (hostChartU Y)).hom ∈ (EActY).actual :=
    (EActY).comp_mem ((EActY).whiskerRight_mem _ ((EActY).rightUnitor_mem _))
      ((EActY).comp_mem (cellLegR_actual Y (hostChartU_actual Y)) (actual_rightUnitorInv (EActY) _))
  have hact := Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) hA
  have h := (AlphY).natural_of_scaledCutState ((FamY).law x) ((FamY).rule x) ((FamY).states x)
    (Y.cellLegRW (hostChartU Y)).hom (cSY) (chartScale_ne Y) (PosLY x) (legU_state Y) (legU_support Y) hact
  exact InducedCategory.hom_ext h

/-- The right leg on `Wᵛ` is the leg moved to `d` conjugated by the right unitor. -/
theorem cellLegR_eq_W {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y) :
    cellLegR Y χ = ((ρ_ (cellWv Y)).inv ▷ H) ≫ Y.cellLegRW χ ≫ (ρ_ (cellWv Y)).hom :=
  Chains.conj_cancel (ρ_ (cellWv Y)) (cellLegR Y χ)

/-- **The strand of every vacuum lift is natural for the right leg on `Wᵛ` of the chart of the twisted vacuum.** -/
theorem strand_natural_cellLegRU (x : Bool) :
    (Chains.StrandPassages.X (PassY) x).Natural (cellLegR Y (hostChartU Y)) := by
  refine (congrArg (fun t => (Chains.StrandPassages.X (PassY) x).Natural t)
    (cellLegR_eq_W Y (hostChartU Y))).mpr ?_
  exact DetectorPassage.natural_comp
    (DetectorPassage.natural_whiskerRight (DetectorPassage.natural_rightUnitor_inv _) _)
    (DetectorPassage.natural_comp (strand_natural_legU Y x) (DetectorPassage.natural_rightUnitor _))

/-- **The passage of the host through `Wᵛ` is natural for the right leg of its chart** (Section 15): the passage
of the host is the cable of the strands, each natural for the leg. -/
theorem hostPass_natural_legU : (BraidedY).hostDetector.Natural (cellLegR Y (hostChartU Y)) :=
  (BraidedY).hostDetector_natural fun p => strand_natural_cellLegRU Y p

end RNatCell

end SymPlGH.Evaluation.Odd.Record
