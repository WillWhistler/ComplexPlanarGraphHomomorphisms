module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutSortPlace
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJWordPointThetaUnit
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutTrace
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutCodeStandard
public import SymPlGH.Evaluation.Odd.Record.CompJCoordSpecial
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The action by places of the comparison code on the cut range by the scaled legs, without a copy basis (Lemma 15.17)

Lemma 15.17 (the product; the unit `ι ⊗ ι`), Lemma 15.17 (the squared norm of the whole
unit is the dimension and the form is standard), Lemma 15.17 (the two legs act on the pair in the middle; S being a
*-representation), Lemma 15.17.

* `RNatCell.jCutSort_pointTheta_unit_at`: the unit law of the slices of the action by the legs scaled by
  `s = jScale n · c_S⁻²` (the unit `ι ⊗ ι` read through the legs, `b s c_S² = 1`);
* `RNatCell.jCutWordCode_unitNorm`: the unit of the code on the cut range has squared norm its dimension (the standard
  norm read from the end cut of a fine cut);
* `RNatCell.jCutSort_placeAction_unitNorm`: **the action by the scaled legs is an action by places**: the product
  at the copied pair restricting at the copied pin, the half square of the right leg, the unit law, and the dagger law
  from the Gram law of the point actions and the standard norm
  (`CodeOpening.pointAction_placeAction_of_gram_smul_unitNorm`); no copy basis of the code is used;
* `RNatCell.jCutSort_scaledPlaceActions_unitNorm`: both fused letters, in the form `JScaledPlaceActionsAt`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.CrossEY Notation.MuCY Notation.cSY Notation.adjTF Notation.CERY_kY Notation.HvY Notation.JCabY
  Notation.JCRY Notation.JCMY SymPlGH.Evaluation.Odd.Record.Notation.dBY Notation.CoY Notation.Pair3Y Notation.RawY

variable (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)
  (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
  (hE : Y.JCutWireNat Dm) (hper : 2 < period)
open scoped Notation.RgY Notation.DtC_KC

/-- **The unit law of the slices of the action of the comparison code on the cut range by the scaled legs**
(Lemma 15.17), on the first letter of the pair, for either fused letter: the unit `ι ⊗ ι` of the code read through
the legs, at the scale `s` with `b s c_S² = 1`. -/
theorem jCutSort_pointTheta_unit_at (L : CrossLaws (DtC)) (i : Fin 2)
    (hw : ∀ j, ((DtC) (RNatSort.comp j)).word = keptWord Y ((XW) ⊗ (XW))) :
    ∑ g, ((openedNewCodes (DtC) L).family.code (Sum.inr (RNatSort.comp i))).η g () •
      (openedCodeOpening (DtC) L (RNatSort.comp i)).pointTheta 0 (fun w => Y.jCutPlaceScale n •
        cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
          (Equiv.cast (congrArg (openedIdx S) (hw i)) w)) g = 1 := by
  have hc : (cSY) ≠ 0 := fun h0 => chartScale_sq_ne_zero Y (by rw [h0, zero_mul])
  have hj := Y.jScale_ne h.n_pos
  have hu₀ : Y.jCutUnit₀ Dm n h = (λ_ (𝟙_ (Detectors.Alpha.AWords (LObjY)))).inv ≫
      (hostLetterUnit (Y := Y) ⊗ₘ hostLetterUnit (Y := Y)) := by
    apply InducedCategory.hom_ext
    rw [Y.jCutUnit₀_hom Dm n h]
    rfl
  have hb : (KC).b * Y.jCutPlaceScale n * ((cSY) * (cSY)) = 1 := by
    show (Y.jScale n)⁻¹ * (Y.jScale n * ((cSY) ^ 2)⁻¹) * ((cSY) * (cSY)) = 1
    rw [inv_mul_cancel_left₀ hj, ← pow_two, inv_mul_cancel₀ (pow_ne_zero 2 hc)]
  exact jWordCode_pointTheta_unit Y (jHostChartW_actual Y) (KC) hu₀ (hw i)
    (openedCodeOpening (DtC) L (RNatSort.comp i)) 0 (Equiv.refl _) (Equiv.refl _) (fun _ _ => rfl) (fun _ => rfl)
    (Y.jCutPlaceScale n) hb

/-- **The unit of the comparison code on the cut range has squared norm its dimension** (Lemma 15.17): the standard
norm `‖b η₀‖² = tr E` read from the end cut of a fine cut, and `tr E` the rank of the range. -/
theorem jCutWordCode_unitNorm (c : FineCut Y.d.conjMirror) {Dw : c.strands.hostObj ⟶ c.strands.hostObj}
    {Dc : c.cHost ⟶ c.cHost} (F : Y.JCutLawFacts c Dm Dw Dc) :
    ((KC).codeR.ηᴴ * (KC).codeR.η) () () = Fintype.card (KC).codeR.H := by
  calc ((KC).codeR.ηᴴ * (KC).codeR.η) () () = (((KC).b • (KC).reads.η₀)ᴴ * ((KC).b • (KC).reads.η₀)) () () := by
        rw [(KC).codeR_η_normSq]
    _ = (KC).reads.E.trace := Y.jCutWordCode_standard Dm n h hs c F.reads F.hv F.hcab
    _ = ((KC).rangeIso * (KC).rangeIsoᴴ).trace :=
        (congrArg Matrix.trace ((KC).rangeIso_range.trans (code_P_eq Y (KC)))).symm
    _ = Fintype.card (Fin (KC).code.P.rank) := (Matrix.trace_mul_comm (KC).rangeIso (KC).rangeIsoᴴ).trans
        ((congrArg Matrix.trace (KC).rangeIso_iso).trans Matrix.trace_one)
    _ = _ := rfl

set_option maxRecDepth 8000
set_option maxHeartbeats 400000 in
/-- **The comparison code on the cut range acts by places through the legs of the chart of the host letters scaled
by `s = jScale n · c_S⁻²`, on the first letter of the pair** (Lemma 15.17): for either fused letter
`i`, the opened code is the code on the cut range on its opened word; the product (2) is the form
(2) of the product at the copied pair, the range being closed under the product before the cut and kept by `r_(J,C)`
on its pair output (both read from the carriers of the fine cut of the end cut), with the passage of the form (2)
restricting at the copied pin to `s` times the passage of the code through the pin and the first letter against the
columns of the code at the copied pin (`hbridge`, on both code indices); the half square comes from the cut
squares of the right leg of the actual chart,
carrying its slot conjugates, with the realized code bridged (`hrb`), the passage through `Wᵛ` natural for the pair
passage (`hB`) and the pin passage literal at the copied point (`hL`); the unit law of the scaled action (`hunit`);
and the coisometry from the end cut read at the carriers of a fine cut (`JCutLawFacts`), which with the standard norm
of the code gives the dagger law. -/
theorem jCutSort_placeAction_unitNorm (L : CrossLaws (DtC)) (i : Fin 2)
    (hw : ∀ j, ((DtC) (RNatSort.comp j)).word = keptWord Y ((XW) ⊗ (XW)))
    (c : FineCut Y.d.conjMirror) {Dw : c.strands.hostObj ⟶ c.strands.hostObj} {Dc : c.cHost ⟶ c.cHost}
    (F : Y.JCutLawFacts c Dm Dw Dc)
    (hbridge : ∀ (v a : (cellPtRead Y).ι (XW) × (cellPtRead Y).ι (XW)) (y₁ y₂ : (KC).codeR.H),
      ∑ y, (KC).embR ((cellPinProdE Y (hw i)).symm (cellPairPt S, v)) y *
          ∑ w, (KC).embR w y₂ * jMulQ Y (KC) (JCRY Dm) (hw i) ((cellPinProdE Y (hw i)).symm (cellPairPt S, a), y)
            (y₁, w) =
        ∑ y, (KC).embR ((cellPinProdE Y (hw i)).symm (cellPairPt S, v)) y *
          ∑ w, (KC).embR w y₂ * (Y.jCutPlaceScale n • cellPinOnPass Y (hw i) ((DtC) (RNatSort.comp i)))
            ((cellPinProdE Y (hw i)).symm (cellPairPt S, a), y) (y₁, w))
    (Xs : RealizedCode (onePairRead Y) ((DtC) (RNatSort.comp i))) (hrb : RealizedBridge Y Xs)
    (hB : ∀ a b, passageBlock (successiveCarrierPassage (cellWvCodePass Y ((DtC) (RNatSort.comp i)))
        (successiveCarrierPassage (oldMix S ((DtC) (RNatSort.comp i)).code ((DtC) (RNatSort.comp i)).word
          ((DtC) (RNatSort.comp i)).emb false)ᴴ
          (oldMix S ((DtC) (RNatSort.comp i)).code ((DtC) (RNatSort.comp i)).word
            ((DtC) (RNatSort.comp i)).emb true)ᴴ)) a b * cellWvPassQ (S := S) =
      cellWvPassQ (S := S) * passageBlock (successiveCarrierPassage (successiveCarrierPassage
        (oldMix S ((DtC) (RNatSort.comp i)).code ((DtC) (RNatSort.comp i)).word
          ((DtC) (RNatSort.comp i)).emb false)ᴴ
        (oldMix S ((DtC) (RNatSort.comp i)).code ((DtC) (RNatSort.comp i)).word
          ((DtC) (RNatSort.comp i)).emb true)ᴴ)
          (cellWvCodePass Y ((DtC) (RNatSort.comp i)))) a b)
    (hL : ∀ k g u, successiveCarrierPassage (oldMix S ((DtC) (RNatSort.comp i)).code ((DtC) (RNatSort.comp i)).word
        ((DtC) (RNatSort.comp i)).emb false)ᴴ
        (oldMix S ((DtC) (RNatSort.comp i)).code ((DtC) (RNatSort.comp i)).word
          ((DtC) (RNatSort.comp i)).emb true)ᴴ (cellPairPt S, k) (g, u) =
      if k = g ∧ u = cellPairPt S then 1 else 0)
    (hunit : ∑ xIdx, ((openedNewCodes (DtC) L).family.code (Sum.inr (RNatSort.comp i))).η xIdx () •
      (openedCodeOpening (DtC) L (RNatSort.comp i)).pointTheta 0 (fun w => Y.jCutPlaceScale n •
        cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
          (Equiv.cast (congrArg (openedIdx S) (hw i)) w)) xIdx = 1) :
    ((openedNewCodes (DtC) L).family.code (Sum.inr (RNatSort.comp i))).PlaceAction
      ((openedCodeOpening (DtC) L (RNatSort.comp i)).pointAction 0 (fun w => Y.jCutPlaceScale n •
        cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
          (Equiv.cast (congrArg (openedIdx S) (hw i)) w))) := by
  have hwJ : keptWord Y Y.jWord = keptWord Y ((XW) ⊗ (XW)) := hw i
  have hχ := jHostChartW_actual Y
  have hμ := jHostMulW_actual Y
  have hR : (JCRY Dm) ∈ (EActY).actual := h.2.2.1
  have hlaws := h.2.1
  have hRR : (JCRY Dm) ≫ (JCRY Dm) = (JCRY Dm) := by with_reducible_and_instances exact hlaws.idem
  have he : (Y.jCutCode Dm n h).e.hom = (JCRY Dm) := Eq.refl (JCRY Dm)
  have hs0 := Y.jCutPlaceScale_ne n h.n_pos
  have hclosed := Y.jCutRange_mulRaw_closed Dm c F.reads F.hv F.hcab
  have hmu : (Y.jCutMul₀ Dm n h).hom = ((JCRY Dm) ⊗ₘ (JCRY Dm)) ≫ pairMidMul (Pair3Y) (𝟙 _) (MuCY) (MuCY) :=
    (Y.jCutMul₀_hom Dm n h).trans (hclosed.trans
      (congrArg (fun z => ((JCRY Dm) ⊗ₘ (JCRY Dm)) ≫ z) (Y.cJMulRaw_eq_pairMidMul)))
  have hMt := mulW_jWord_pinForm Y (KC) hR hmu hwJ
  have hJP := Y.jCutRange_pair3_keep Dm hE c F.hv hRR
  have hq := fun a b y₁ w => jMulPass_hq Y (KC) hR hRR he hJP hwJ a b y₁ w
  have hAM0 := jHostChartW_carries_of_code_pin Y (KC) (cellPairPass_old Y Y.jWord) hwJ hχ hμ
    (jMulQ Y (KC) (JCRY Dm) hwJ) (jMulPass Y (KC) (JCRY Dm) hwJ) (jWordCode_pin_fix Y (KC) hwJ) hMt hq
  have hss : Y.jCutPlaceScale n • ((Y.jCutPlaceScale n)⁻¹ • jMulQ Y (KC) (JCRY Dm) hwJ) =
      jMulQ Y (KC) (JCRY Dm) hwJ := by
    rw [smul_smul, mul_inv_cancel₀ hs0, one_smul]
  have hAM1 := coordAct_mul_smul (KC).embR (KC).codeR.m
    (fun w => cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
      (Equiv.cast (congrArg (openedIdx S) hwJ) w))
    ((Y.jCutPlaceScale n)⁻¹ • jMulQ Y (KC) (JCRY Dm) hwJ) (Y.jCutPlaceScale n) (by rw [hss]; exact hAM0)
  have hsupp : ∀ w₁, (cellPinProdE Y hwJ w₁).1 ≠ cellPairPt S →
      cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
        (Equiv.cast (congrArg (openedIdx S) hwJ) w₁) = 0 := fun w₁ hne => by
    have e0 := cellPinAct_prodE_of_legSupport Y hwJ (jRealWord_pair_wire Y) (jRealWord_pair_wire Y)
      (cellLegR_actual Y hχ) (cellLegL_actual Y hχ) (cellLegL_cut Y Y.jHostChartW) (cellLegRChart Y Y.jHostChartW)
      (cellMidR_legR_jHostChartW Y hχ) (cellPinProdE Y hwJ w₁)
    simp only [Equiv.symm_apply_apply] at e0
    rw [e0]
    simp only [hne, ite_false]
  have hb : ∀ v w₁, (cellPinProdE Y hwJ v).1 = cellPairPt S → (cellPinProdE Y hwJ w₁).1 = cellPairPt S →
      ∀ y₁ y₂, ∑ y, (KC).embR v y * ∑ w, (KC).embR w y₂ * jMulQ Y (KC) (JCRY Dm) hwJ (w₁, y) (y₁, w) =
        ∑ y, (KC).embR v y * ∑ w, (KC).embR w y₂ *
          (Y.jCutPlaceScale n • cellPinOnPass Y (hw i) ((DtC) (RNatSort.comp i))) (w₁, y) (y₁, w) :=
    fun v w₁ hpv hpin y₁ y₂ => by
      have hw₁ : (cellPinProdE Y (hw i)).symm (cellPairPt S, (cellPinProdE Y (hw i) w₁).2) = w₁ := by
        rw [show (cellPairPt S, (cellPinProdE Y (hw i) w₁).2) = cellPinProdE Y (hw i) w₁ from
          Prod.ext hpin.symm rfl, Equiv.symm_apply_apply]
      have hv : (cellPinProdE Y (hw i)).symm (cellPairPt S, (cellPinProdE Y (hw i) v).2) = v := by
        rw [show (cellPairPt S, (cellPinProdE Y (hw i) v).2) = cellPinProdE Y (hw i) v from
          Prod.ext hpv.symm rfl, Equiv.symm_apply_apply]
      rw [← hw₁, ← hv]
      exact hbridge _ _ y₁ y₂
  have hAM := coordAct_mul_congr_two (KC).embR (KC).codeR.m
    (fun w => Y.jCutPlaceScale n • cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
      (Equiv.cast (congrArg (openedIdx S) hwJ) w))
    ((Y.jCutPlaceScale n)⁻¹ • jMulQ Y (KC) (JCRY Dm) hwJ)
    (cellPinOnPass Y (hw i) ((DtC) (RNatSort.comp i)))
    (contract_congr_two_of_supp (KC).embR _ (jMulQ Y (KC) (JCRY Dm) hwJ)
      (cellPinOnPass Y (hw i) ((DtC) (RNatSort.comp i))) (Y.jCutPlaceScale n) hs0
      (fun w₁ => (cellPinProdE Y hwJ w₁).1 = cellPairPt S)
      (fun w₁ hne => by simp only [hsupp w₁ hne, smul_zero]) hb) hAM1
  have sq := cutSquare_of_conjNatE Xs (cellLegR_actual Y hχ) (conjNatE_cellLegR (conjNatE_jHostChartW Y)) hrb
  have hsq0 := cellPinOnAct_halfSquare_first Y (DtC) L (RNatSort.comp i) (hw i) (jRealWord_pair_wire Y)
    (jRealWord_pair_wire Y) (cellLegR_actual Y hχ) (cellLegL_actual Y hχ) (cellLegL_cut Y Y.jHostChartW) Xs sq hB hL
  have hsq := coordAct_halfSquare_smul
    (fun y k => passageBlock ((pairFirstCarrier period (openedNewCodes (DtC) L).V' (openedNewCodes (DtC) L).W' 0).pass
      (Sum.inr (RNatSort.comp i))) y k)
    (fun x => cellPinOnAct Y (hw i) (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW) x)
    (cellPinOnPass Y (hw i) ((DtC) (RNatSort.comp i))) (Y.jCutPlaceScale n) hsq0
  have hM := cellJCutCode_pinAct_coisometry Y (KC) hwJ c Dm F.reads F.hv F.hcab n h.2.1.gram he
  have hM' := (coordPointAct_gram_reindex (KC).embR (fun w => cellPinAct Y (cellLegR Y Y.jHostChartW)
    (cellLegL Y Y.jHostChartW) (Equiv.cast (congrArg (openedIdx S) hwJ) w)) (Equiv.refl _) (Equiv.refl _)
    (openedCodeOpening (DtC) L (RNatSort.comp i)).emb (fun _ _ => rfl)).trans hM
  exact (openedCodeOpening (DtC) L (RNatSort.comp i)).pointAction_placeAction_of_gram_smul_unitNorm 0
    (Y.jCutPlaceScale n) _ (cellPinOnPass Y (hw i) ((DtC) (RNatSort.comp i))) rfl
    (Y.jCutWordCode_unitNorm Dm n h hs c F) hAM hsq hunit _ hM' (Y.jCutPlaceScale_norm n h.n_pos)

set_option maxRecDepth 512

/-- **Both comparison codes on the cut range act by places through the scaled legs of the chart of the host letters**
(Lemma 15.17), in the form `JScaledPlaceActionsAt` at the scale `s = jScale n · c_S⁻²`, without a copy
basis: the action on the first letter of the pair at each fused letter (`jCutSort_placeAction_unitNorm`), read at the
second fused letter along the unitaries of the source. -/
theorem jCutSort_scaledPlaceActions_unitNorm (L : CrossLaws (DtC))
    (hw : ∀ j, ((DtC) (RNatSort.comp j)).word = keptWord Y ((XW) ⊗ (XW)))
    (hV : ∀ t m, ((DtC) t).passV m = restrictProbePassage (srcMat D m) (((DtC) t).passW m))
    (c : FineCut Y.d.conjMirror) {Dw : c.strands.hostObj ⟶ c.strands.hostObj} {Dc : c.cHost ⟶ c.cHost}
    (F : Y.JCutLawFacts c Dm Dw Dc)
    (hbridge : ∀ (i : Fin 2) (v a : (cellPtRead Y).ι (XW) × (cellPtRead Y).ι (XW)) (y₁ y₂ : (KC).codeR.H),
      ∑ y, (KC).embR ((cellPinProdE Y (hw i)).symm (cellPairPt S, v)) y *
          ∑ w, (KC).embR w y₂ * jMulQ Y (KC) (JCRY Dm) (hw i) ((cellPinProdE Y (hw i)).symm (cellPairPt S, a), y)
            (y₁, w) =
        ∑ y, (KC).embR ((cellPinProdE Y (hw i)).symm (cellPairPt S, v)) y *
          ∑ w, (KC).embR w y₂ * (Y.jCutPlaceScale n • cellPinOnPass Y (hw i) ((DtC) (RNatSort.comp i)))
            ((cellPinProdE Y (hw i)).symm (cellPairPt S, a), y) (y₁, w))
    (Xs : ∀ i : Fin 2, RealizedCode (onePairRead Y) ((DtC) (RNatSort.comp i)))
    (hrb : ∀ i : Fin 2, RealizedBridge Y (Xs i))
    (hB : ∀ (i : Fin 2) a b, passageBlock (successiveCarrierPassage (cellWvCodePass Y ((DtC) (RNatSort.comp i)))
        (successiveCarrierPassage (oldMix S ((DtC) (RNatSort.comp i)).code ((DtC) (RNatSort.comp i)).word
          ((DtC) (RNatSort.comp i)).emb false)ᴴ
          (oldMix S ((DtC) (RNatSort.comp i)).code ((DtC) (RNatSort.comp i)).word
            ((DtC) (RNatSort.comp i)).emb true)ᴴ)) a b * cellWvPassQ (S := S) =
      cellWvPassQ (S := S) * passageBlock (successiveCarrierPassage (successiveCarrierPassage
        (oldMix S ((DtC) (RNatSort.comp i)).code ((DtC) (RNatSort.comp i)).word
          ((DtC) (RNatSort.comp i)).emb false)ᴴ
        (oldMix S ((DtC) (RNatSort.comp i)).code ((DtC) (RNatSort.comp i)).word
          ((DtC) (RNatSort.comp i)).emb true)ᴴ)
          (cellWvCodePass Y ((DtC) (RNatSort.comp i)))) a b)
    (hL : ∀ (i : Fin 2) k g u, successiveCarrierPassage (oldMix S ((DtC) (RNatSort.comp i)).code
        ((DtC) (RNatSort.comp i)).word ((DtC) (RNatSort.comp i)).emb false)ᴴ
        (oldMix S ((DtC) (RNatSort.comp i)).code ((DtC) (RNatSort.comp i)).word
          ((DtC) (RNatSort.comp i)).emb true)ᴴ (cellPairPt S, k) (g, u) =
      if k = g ∧ u = cellPairPt S then 1 else 0)
    (hunit : ∀ i : Fin 2, ∑ xIdx, ((openedNewCodes (DtC) L).family.code (Sum.inr (RNatSort.comp i))).η xIdx () •
      (openedCodeOpening (DtC) L (RNatSort.comp i)).pointTheta 0 (fun w => Y.jCutPlaceScale n •
        cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
          (Equiv.cast (congrArg (openedIdx S) (hw i)) w)) xIdx = 1) :
    ∀ j, ((openedNewCodes (DtC) L).family.code (Sum.inr (RNatSort.comp j))).PlaceAction
      (openedPointAction (DtC) L (fun j x => Y.jCutPlaceScale n • Y.cellLegsAct (DtC) Y.jHostChartW hw j x) j) :=
  Y.jCutSort_scaledPlaceActions_of_first Dm n h hs hE hper L hw hV fun i =>
    Y.jCutSort_placeAction_unitNorm Dm n h hs hE hper L i hw c F (hbridge i) (Xs i) (hrb i) (hB i) (hL i) (hunit i)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
