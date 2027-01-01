module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegLamNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.CellActDvNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartLamLegPremises
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsCrossL
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The left leg of the chart through `Λ` crosses the turned right actions of the blocks (Lemmas 15.16 and 15.17)

Lemma 15.16 (the anchor rule on the block of a position), Section 15 (the cancellation of a cut
letter), Lemma 15.17 (the left leg of `J` acts by the left action on `S`), Lemma 15.17.

The mirror of `CellLegLamNatural` on the left. The left leg of the chart through `Λ`, moved to `dᵛ`, is `I^*` beside
`dᵛ` followed by the left leg of the chart on the two probes (`legLWLam_eq`); that leg is the left action of the probes
on `dᵛ` through the cap (`legLWLamP_eq`), carrying the product state to the scale of the chart times the state of `dᵛ`
cut by the position (`legLWLamP_state`). It is cut by the position on the left of its output, so the anchor rule
applies through the cancellation of the cut dual letter (`strand_natural_legLWLamP`). Hence:

* `legsNaturalL_jHostChartLam`: **the strand of every vacuum lift is natural for the left leg of the chart through
  `Λ` moved to `dᵛ`**;
* `legsCrossBlocksL_jHostChartLam`: **that leg commutes with the turned right action of every block on `dᵛ`**, from
  the crossing of the charts (`cellChartLamCross`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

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

/-- **The chart on the probe letters through `Λ` is cut at the output by the left action of the position.** -/
theorem lamProbe_lact : ((LamPY) ≫ Y.jHostChartL).hom ≫
      lact (PosEY) (Detectors.Alpha.aread (LObjY) (cellW Y ⊗ cellWv Y)) = ((LamPY) ≫ Y.jHostChartL).hom := by
  have e : (IY) ≫ Y.jHostChartW = Y.jHostChartL := InducedCategory.hom_ext (Y.jHostChartL_eq).symm
  have hL : Y.jHostChartL.hom ≫ lact (PosEY) (Detectors.Alpha.aread (LObjY) (cellW Y ⊗ cellWv Y)) =
      Y.jHostChartL.hom :=
    (congrArg (fun t => InducedCategory.Hom.hom t ≫
        lact (PosEY) (Detectors.Alpha.aread (LObjY) (cellW Y ⊗ cellWv Y))) e.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg ((IY).hom ≫ ·) (jHostChartW_lact Y)).trans
        (congrArg InducedCategory.Hom.hom e)))
  exact (Category.assoc _ _ _).trans (congrArg ((LamPY).hom ≫ ·) hL)

/-- **The left leg of the chart through `Λ`, moved to `dᵛ`, is `I^*` beside `dᵛ` followed by the left leg on the
probes.** -/
theorem legLWLam_eq : Y.cellLegLW Y.jHostChartLam =
    ((AWY).adjoint (IY) ▷ wireListWord Y [false]) ≫ Y.cellLegLW ((LamPY) ≫ Y.jHostChartL) := by
  exact (congrArg (fun t => ((Y.jRealWord ⊗ Y.jRealWord) ◁ (ρ_ (cellW Y)).hom) ≫ t ≫ (ρ_ (cellW Y)).inv)
    ((congrArg (cellLegL Y) Y.jHostChartLam_eq).trans
      (cellLegL_comp ((AWY).adjoint (IY)) ((LamPY) ≫ Y.jHostChartL)))).trans
    (Chains.front_exchange_left _ _ _ _)

/-- **The left leg of the chart through `Λ` on the probes, moved to `dᵛ`, is the left action through the cap of
`dᵛ`.** -/
theorem legLWLamP_eq : Y.cellLegLW ((LamPY) ≫ Y.jHostChartL) =
    ((((LamPY) ≫ Y.jHostChartL) ≫ cellPadUnitors Y) ▷ wireListWord Y [false]) ≫ cellLeftActDv Y := by
  exact (cellLegLW_eq_cap Y _ (Y.lamProbe_lact)).trans
    (Chains.leftAct_of_pad (cellPadUnitors Y) (cellLeftActDv Y) _ _ (cellPad_leftActDv Y)).symm

/-- **The left leg of the chart through `Λ` on the probes carries the product state to the scale of the chart times
the state of `dᵛ` cut by the position** (Lemmas 15.16 and 15.17). -/
theorem legLWLamP_state : (AlphY).rstate (Y.probeWord ⊗ wireListWord Y [false]) ≫
    (Y.cellLegLW ((LamPY) ≫ Y.jHostChartL)).hom = ((cSY) • (PosEY)) ≫ (AlphY).rstate (wireListWord Y [false]) := by
  refine Exists.elim Y.jCompInputs_cell fun c hc => Exists.elim hc fun n hn => Exists.elim hn fun h _ => ?_
  have hl : (AlphY).rstate Y.probeWord ≫ (LamY) = (hostLetterUnit (Y := Y)).hom := Y.cellLambda_unit c n h
  have hc : (AlphY).rstate Y.probeWord ≫ (((LamPY) ≫ Y.jHostChartL) ≫ cellPadUnitors Y).hom =
      (hostLetterUnit (Y := Y) ≫ Y.jHostChartL).hom ≫ (cellPadUnitors Y).hom := by
    change (AlphY).rstate Y.probeWord ≫ ((LamY) ≫ Y.jHostChartL.hom) ≫ (cellPadUnitors Y).hom = _
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (cellPadUnitors Y).hom)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Y.jHostChartL.hom) hl)))
  have hA := hostAnchor_ext Y
  have hR := cellLeftActDv_read Y
  have hsn := ChainData.snake_W_adj (D := ExtCY)
  have k := Chains.state_capActL_cut ((EDagY).adjoint (ExtCY).cap) ((EDagY).adjoint (ExtCY).cup) hsn (PosEY)
    (posE_idem Y) (cellLeftActDv Y).hom hR ((AlphY).rstate (wireListWord Y [false]))
  have eh := congrArg InducedCategory.Hom.hom Y.legLWLamP_eq
  have e1 : (AlphY).rstate (Y.probeWord ⊗ wireListWord Y [false]) ≫
      ((((LamPY) ≫ Y.jHostChartL) ≫ cellPadUnitors Y) ▷ wireListWord Y [false] ≫ cellLeftActDv Y).hom =
      (λ_ (𝟙_ _)).inv ≫ (((AlphY).rstate Y.probeWord ≫ (((LamPY) ≫ Y.jHostChartL) ≫ cellPadUnitors Y).hom) ⊗ₘ
        (AlphY).rstate (wireListWord Y [false])) ≫ (cellLeftActDv Y).hom :=
    state_tensor_whiskerRight_comp (λ_ (𝟙_ _)).inv ((AlphY).rstate Y.probeWord)
      (((LamPY) ≫ Y.jHostChartL) ≫ cellPadUnitors Y).hom ((AlphY).rstate (wireListWord Y [false]))
      (cellLeftActDv Y).hom
  have hcA := hc.trans (congrArg (· ≫ (cellPadUnitors Y).hom) hA)
  have g := state_tensor_smul_comp_left (λ_ (𝟙_ _)).inv (cSY)
    ((EDagY).adjoint (ExtCY).cap ≫ lact (PosEY) ((ExtCY).letter false ⊗ (ExtCY).letter true) ≫
      ract (PosEY) ((ExtCY).letter false ⊗ (ExtCY).letter true)) (cellPadUnitors Y).hom
    ((AlphY).rstate (wireListWord Y [false])) (cellLeftActDv Y).hom
  refine (congrArg (_ ≫ ·) eh).trans ?_
  exact e1.trans ((whisker_eq _ (eq_whisker (congrArg (· ⊗ₘ _) hcA) _)).trans
    (g.trans ((congrArg ((cSY) • ·) k).trans (Linear.smul_comp _ _ _ _ _ _).symm)))

/-- **The strand of every vacuum lift is natural for the left leg of the chart through `Λ` on the probes, moved to
`dᵛ`** (Lemma 15.16 on the block of the position, Section 15): the leg carries the product state to the scale of the
chart times the cut state of `dᵛ`, its tensor with the dual letter followed by the right action of the position is
actual, and the dual letter cut by the position cancels. -/
theorem strand_natural_legLWLamP (x : Bool) :
    (Chains.StrandPassages.X (PassY) x).Natural (Y.cellLegLW ((LamPY) ≫ Y.jHostChartL)) := by
  have hgL : ((LamPY) ≫ Y.jHostChartL).hom ∈ (EActY).actual :=
    (EActY).comp_mem (cellLambdaW_actual_Y Y) (jHostChartL_actual Y)
  have hA : (Y.cellLegLW ((LamPY) ≫ Y.jHostChartL)).hom ∈ (EActY).actual :=
    (EActY).comp_mem ((EActY).whiskerLeft_mem _ ((EActY).rightUnitor_mem _))
      ((EActY).comp_mem (cellLegL_actual Y hgL) (actual_rightUnitorInv (EActY) _))
  have hgram : ∃ y : 𝟙_ _ ⟶ 𝟙_ _, CutCancel.gram (d := EDagY) (ExtCY).cup (PosEY) ≫ y = 𝟙 _ :=
    cellPosE_gram_inv (C := C) (finite := finite) Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
  have hact : (AlphY).realize
      (U := FreeMonoidalCategory.tensor (Y.probeWord ⊗ wireListWord Y [false])
        (FreeMonoidalCategory.of (Sum.inl true)))
      (V := FreeMonoidalCategory.tensor (wireListWord Y [false]) (FreeMonoidalCategory.of (Sum.inl true)))
      (((Y.cellLegLW ((LamPY) ≫ Y.jHostChartL)).hom ▷ (AlphY).obj (Sum.inl true)) ≫ ract (PosEY) _) ∈
        (EActY).actual :=
    Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY)
      ((EActY).comp_mem ((EActY).whiskerRight_mem _ hA) (ract_mem_of (posE_actual Y) _))
  have h := (AlphY).natural_of_scaledCutCancel ((FamY).law x) ((FamY).rule x) ((FamY).states x)
    (U := Y.probeWord ⊗ wireListWord Y [false]) (V := wireListWord Y [false]) (w := Sum.inl true)
    (cup := (ExtCY).cup) (posE_idem Y) hgram (PosLY x) (Y.cellLegLW ((LamPY) ≫ Y.jHostChartL)).hom (cSY)
    (chartScale_ne Y) Y.legLWLamP_state hact
  exact InducedCategory.hom_ext h

/-- **The strand of every vacuum lift is natural for the left leg of the chart through `Λ`, moved to `dᵛ`**
(Section 15). -/
theorem legsNaturalL_jHostChartLam : Y.LegsNaturalL Y.jHostChartLam := by
  intro x
  exact (congrArg (fun t => (Chains.StrandPassages.X (PassY) x).Natural t) Y.legLWLam_eq).mpr
    (DetectorPassage.natural_comp (DetectorPassage.natural_whiskerRight (Y.natX_probeIncl x) _)
      (Y.strand_natural_legLWLamP x))

/-- **The left leg of the chart through `Λ` commutes with the turned right action of every block on `dᵛ`**
(Lemma 15.17). -/
theorem legsCrossBlocksL_jHostChartLam : Y.LegsCrossBlocksL Y.jHostChartLam := by
  have a := legsCrossBlocksL_of_chartCross Y.jHostChartLam (jHostChartLam_lact Y) Y.legsNaturalL_jHostChartLam
    Y.cellChartLamCross
  exact a

end RNatCell

end SymPlGH.Evaluation.Odd.Record
