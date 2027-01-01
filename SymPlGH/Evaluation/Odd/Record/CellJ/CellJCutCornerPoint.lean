module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutLiftCommCorners
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJPointHost
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJPointPass
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# Braided commutative corners of the code on the cut range from a central point (Lemma 15.17)

Lemma 15.17 (the ordinary end cuts select the
diagonal part).

For the code on the cut range, as an algebra of detector ranges on the lift word (`jBtcCut`):

* `JCutCornerIdealOr`, `JCutCornerUnitNorm`: at every simple-unit corner a zero unit or a diagonal ideal, and the
  standard norm; `jCutCornersComm_of_idealOr`: together they give braided commutative corners;
* `JCutPointIdeal`: a central idempotent point on the lift word with a braided commutative ideal, the unit a map out
  of it; `jCutCornerIdealOr_of_point`, `jCutCornersComm_of_point`;
* `jCutPointIdeal_of_host`: such a point from a point on the two host letters in the cut range;
* `jCutPointIdeal_of_hostPoint`, `jCutCornersComm_of_hostPoint`, `jCutLiftComm_of_hostPoint`: **the host point
  gives it**, once its square is fixed by the self-crossing of the lift word read on the host letters.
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.CompactOpening SymPlGH.IdempotentCompletion CategoryTheory.Idempotents

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal SymPlGH.IdempotentCompletion.symmetric


namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)


open scoped Notation.ExtCY_2 Notation.LObjY Notation.AlphY Notation.EActY Notation.EDagY Notation.RngY Notation.QPY
  Notation.JRgY Notation.RawY Notation.InclY Notation.PLiftY Notation.UReal Notation.HutY_2 Notation.PFixY
  Notation.PLawY Notation.PSymmY Notation.PairW Notation.PLL Notation.CoY Notation.JCRY Notation.etaY Notation.InclActY
  Notation.HY

variable (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)
  (hE : Y.JCutWireNat Dm)

/-- **At every simple-unit corner the algebra of the code on the cut range has zero unit or a diagonal ideal**
(Lemma 15.17). -/
def JCutCornerIdealOr : Prop :=
  ∀ (o : 𝟙_ (NaturalComponent Y.jXs Y.jGens) ⟶ 𝟙_ (NaturalComponent Y.jXs Y.jGens))
    [Fact (UnitProj (tcDagger Y.jXs Y.jGens) o)], SimpleUnit (tcDagger Y.jXs Y.jGens) o →
      (Y.jCutCornerAlg Dm n h hE o).unit = 0 ∨ CornerIdeal (Y.jCutCornerAlg Dm n h hE o)

/-- **The standard norm of the algebra of the code on the cut range at every simple-unit corner** (Lemma 15.17: the
squared norm of the whole unit is the dimension and the form is standard). -/
def JCutCornerUnitNorm : Prop :=
  ∀ (o : 𝟙_ (NaturalComponent Y.jXs Y.jGens) ⟶ 𝟙_ (NaturalComponent Y.jXs Y.jGens))
    [Fact (UnitProj (tcDagger Y.jXs Y.jGens) o)], SimpleUnit (tcDagger Y.jXs Y.jGens) o →
      CornerUnitNorm (Y.jCutCornerAlg Dm n h hE o)

set_option maxHeartbeats 800000 in
/-- **The standard norm and a diagonal ideal at a simple-unit corner give the norm and the ideal in a fibre there**
(Lemma 15.17). -/
theorem jCutCornerNormIdealAt_of (hN : Y.JCutCornerUnitNorm Dm n h hE)
    (o : 𝟙_ (NaturalComponent Y.jXs Y.jGens) ⟶ 𝟙_ (NaturalComponent Y.jXs Y.jGens))
    [Fact (UnitProj (tcDagger Y.jXs Y.jGens) o)] (ho : SimpleUnit (tcDagger Y.jXs Y.jGens) o)
    (hx : CornerIdeal (Y.jCutCornerAlg Dm n h hE o)) : CornerNormIdealAt (Y.jCutCornerAlg Dm n h hE o) := by
  have hn := hN o ho
  have a := Detectors.Alpha.liftPairRange_cornerNormIdealAt (D := ExtCY) (S := (ExtCY).side) (side := id)
    (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (PLiftY) (fun k => ((UReal) k).unit_retract)
    (PFixY) (HutY) (PLawY) (PSymmY) (x₁ := true) (x₂ := false) (Y.jLiftCutLaws Dm n h)
    (Detectors.Alpha.aAmbient_rows _ (ReadWords.wordRows _))
    (Detectors.Alpha.aAmbient_finiteDimensional _ (ReadWords.word_finiteDimensional _)) Y.jLiftDuals ho
    (fun b => Detectors.Alpha.UnitRealization.unit_norm ((UReal) b))
    (fun b => Detectors.Alpha.UnitRealization.unit_norm_ne ((UReal) b))
    (Y.jBtcCut_central Dm n h hE).1 (Y.jBtcCut_central Dm n h hE).2.1 (Y.jBtcCut_central Dm n h hE).2.2 hn hx
  exact a

set_option maxHeartbeats 800000 in
/-- **The standard norm and a diagonal ideal at a simple-unit corner give corner block data there**
(Lemma 15.17). -/
theorem jCutCornerDataAt_of (hN : Y.JCutCornerUnitNorm Dm n h hE)
    (o : 𝟙_ (NaturalComponent Y.jXs Y.jGens) ⟶ 𝟙_ (NaturalComponent Y.jXs Y.jGens))
    [Fact (UnitProj (tcDagger Y.jXs Y.jGens) o)] (ho : SimpleUnit (tcDagger Y.jXs Y.jGens) o)
    (hx : CornerIdeal (Y.jCutCornerAlg Dm n h hE o)) : CornerDataAt (Y.jCutCornerAlg Dm n h hE o) := by
  have ha : Y.jScale n ≠ 0 := Y.jScale_ne h.n_pos
  have hb : (Y.jScale n)⁻¹ ≠ 0 := inv_ne_zero ha
  have hP := Y.jCutCornerNormIdealAt_of Dm n h hE hN o ho hx
  have a := Detectors.Alpha.liftPairRange_cornerDataAt (D := ExtCY) (S := (ExtCY).side) (side := id)
    (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (PLiftY) (fun k => ((UReal) k).unit_retract)
    (PFixY) (HutY) (PLawY) (PSymmY) (x₁ := true) (x₂ := false) (Y.jLiftCutLaws Dm n h) ha hb (ExtCY).finite
    (Detectors.Alpha.aAmbient_rows _ (ReadWords.wordRows _))
    (Detectors.Alpha.aAmbient_finiteDimensional _ (ReadWords.word_finiteDimensional _)) Y.jLiftDuals ho
    (Y.jBtcCut_central Dm n h hE).1 (Y.jBtcCut_central Dm n h hE).2.1 (Y.jBtcCut_central Dm n h hE).2.2 hP
  exact a

/-- **The standard norm and a zero unit or a diagonal ideal at every corner give braided commutative corners** of
the code on the cut range (Lemma 15.17). -/
theorem jCutCornersComm_of_idealOr (hN : Y.JCutCornerUnitNorm Dm n h hE) (hX : Y.JCutCornerIdealOr Dm n h hE) :
    Y.JCutCornersComm Dm n h hE :=
  fun o _ ho => (hX o ho).elim (fun h0 => FrobeniusAlgebra.braided_comm_of_unit_eq_zero _ h0)
    (fun hx => braided_comm_of_cornerDataAt (Y.jCutCornerDataAt_of Dm n h hE hN o ho hx))

/-- **A central idempotent point of the code on the cut range on the lift word with a braided commutative ideal**
(Lemma 15.17): a point of the range, central for the detector ranges, whose left and right products agree,
idempotent, whose left product has its square fixed by the cabled self-crossing before the product, the unit being a
map out of the point. -/
def JCutPointIdeal : Prop :=
  ∃ w : Decision.Spaces.Words.real Y.jLiftRanges.letter .empty ⟶
      Decision.Spaces.Words.real Y.jLiftRanges.letter (.tensor (.letter true) (.letter false)),
    IsCentral Y.jLiftRanges.tcRangeCentralLetters (U := .empty) (W := .tensor (.letter true) (.letter false)) w ∧
    w ≫ (Y.jBtcCut Dm n h).e = w ∧ (Y.jBtcCut Dm n h).wordPointL w = (Y.jBtcCut Dm n h).wordPointR w ∧
    w ≫ (Y.jBtcCut Dm n h).wordPointL w = w ∧
    (((Y.jBtcCut Dm n h).wordPointL w ⊗ₘ (Y.jBtcCut Dm n h).wordPointL w) ≫
        Y.jLiftRanges.tcRangeCentralLetters.crossing (.tensor (.letter true) (.letter false))
          (Decision.Spaces.Words.real Y.jLiftRanges.letter (.tensor (.letter true) (.letter false))) ≫
        (Y.jBtcCut Dm n h).mul =
      ((Y.jBtcCut Dm n h).wordPointL w ⊗ₘ (Y.jBtcCut Dm n h).wordPointL w) ≫ (Y.jBtcCut Dm n h).mul) ∧
    ∃ s : Decision.Spaces.Words.real Y.jLiftRanges.letter (.tensor (.letter true) (.letter false)) ⟶
        Decision.Spaces.Words.real Y.jLiftRanges.letter (.tensor (.letter true) (.letter false)),
      (Y.jBtcCut Dm n h).unit = w ≫ s

/-- **A central idempotent point with a braided commutative ideal gives, at every simple-unit corner, a zero unit or
a diagonal ideal** (Lemma 15.17). -/
theorem jCutCornerIdealOr_of_point (hP : Y.JCutPointIdeal Dm n h) : Y.JCutCornerIdealOr Dm n h hE :=
  fun o _ _ => hP.elim fun w hw' => hw'.2.2.2.2.2.elim fun s hunit =>
    (Y.jBtcCut Dm n h).cornerAlgebra_unit_or_pointIdeal Y.jLiftRanges.tcRangeCentralLetters
      (Y.jBtcCut_central Dm n h hE).1 (Y.jBtcCut_central Dm n h hE).2.1 (Y.jBtcCut_central Dm n h hE).2.2 o w hw'.1
      hw'.2.1 hw'.2.2.1 hw'.2.2.2.1 hw'.2.2.2.2.1 s hunit

/-- **The standard norm and a central idempotent point with a braided commutative ideal give braided commutative
corners** of the code on the cut range (Lemma 15.17). -/
theorem jCutCornersComm_of_point (hN : Y.JCutCornerUnitNorm Dm n h hE) (hP : Y.JCutPointIdeal Dm n h) :
    Y.JCutCornersComm Dm n h hE :=
  Y.jCutCornersComm_of_idealOr Dm n h hE hN (Y.jCutCornerIdealOr_of_point Dm n h hE hP)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
/-- **A central idempotent point with a braided commutative ideal on the host letters in the cut range gives
`JCutPointIdeal`** (Lemma 15.17). -/
theorem jCutPointIdeal_of_host (q : 𝟙_ _ ⟶ HY) (hq : q ≫ (Y.jCutFrob Dm n h).e = q)
    (hc : Structure.RangeFrobenius.carrierL (Y.jCutFrob Dm n h).mul q =
      Structure.RangeFrobenius.carrierR (Y.jCutFrob Dm n h).mul q)
    (hxx : q ≫ Structure.RangeFrobenius.carrierL (Y.jCutFrob Dm n h).mul q = q)
    (hcomm : (Structure.RangeFrobenius.carrierL (Y.jCutFrob Dm n h).mul q ⊗ₘ
        Structure.RangeFrobenius.carrierL (Y.jCutFrob Dm n h).mul q) ≫
        (((EDagY).adjoint (InclY) ⊗ₘ (EDagY).adjoint (InclY)) ≫ Y.jLiftCrossW ≫ ((InclY) ⊗ₘ (InclY))) ≫
          (Y.jCutFrob Dm n h).mul =
      (Structure.RangeFrobenius.carrierL (Y.jCutFrob Dm n h).mul q ⊗ₘ
        Structure.RangeFrobenius.carrierL (Y.jCutFrob Dm n h).mul q) ≫ (Y.jCutFrob Dm n h).mul)
    (sh : HY ⟶ HY) (hunit : (Y.jCutFrob Dm n h).unit = q ≫ sh)
    (hgN : ∀ y, (Detectors.Alpha.aWordDetector (w := FreeMonoidalCategory.of (Sum.inr (Sum.inr y)))
      ((Detectors.Alpha.liftFamily (D := ExtCY) (S := (ExtCY).side) (side := id) (fun k => ((UReal) k).toReal)
        (fun k => ((UReal) k).retract) (PLiftY) (fun k => ((UReal) k).unit_retract) (PFixY) (HutY) (PLawY)).letters
          y)).Natural (InducedCategory.homMk (q ≫ (EDagY).adjoint (InclY)) :
            𝟙_ (Detectors.Alpha.AWords (Detectors.Alpha.lobj (PLiftY))) ⟶
              Detectors.Alpha.liftPairWord (PLiftY) true false))
    (hgu : ∀ v, ObjNatural (Passage.ofUnit (Detectors.Alpha.aread (Detectors.Alpha.lobj (PLiftY)) v))
      (Detectors.Alpha.liftPairPass (D := ExtCY) (S := (ExtCY).side) (side := id) (fun k => ((UReal) k).toReal)
        (fun k => ((UReal) k).retract) (PLiftY) (fun k => ((UReal) k).unit_retract) (PFixY) (HutY) (PLawY) true
        false v) (q ≫ (EDagY).adjoint (InclY)))
    (hsN : ∀ y, (Detectors.Alpha.aWordDetector (w := FreeMonoidalCategory.of (Sum.inr (Sum.inr y)))
      ((Detectors.Alpha.liftFamily (D := ExtCY) (S := (ExtCY).side) (side := id) (fun k => ((UReal) k).toReal)
        (fun k => ((UReal) k).retract) (PLiftY) (fun k => ((UReal) k).unit_retract) (PFixY) (HutY) (PLawY)).letters
          y)).Natural (InducedCategory.homMk ((InclY) ≫ sh ≫ (EDagY).adjoint (InclY)) :
            Detectors.Alpha.liftPairWord (PLiftY) true false ⟶ Detectors.Alpha.liftPairWord (PLiftY) true false)) :
    Y.JCutPointIdeal Dm n h := by
  have hP := (Y.jCutFrob Dm n h).pull_pointLaws (InclY) (Y.jCutFrob_pdd Dm n h) (Y.jCutFrob_pdd' Dm n h) hq hc hxx
    Y.jLiftCrossW hcomm sh hunit
  have a := Detectors.Alpha.liftPairRange_pointIdeal (D := ExtCY) (S := (ExtCY).side) (side := id)
    (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (PLiftY) (fun k => ((UReal) k).unit_retract)
    (PFixY) (HutY) (PLawY) (PSymmY) (Y.jLiftCutPull Dm n h) (Y.jLiftCutLaws Dm n h) (q ≫ (EDagY).adjoint (InclY))
    hgN hgu hP.1 hP.2.1 hP.2.2.1 Y.jLiftCrossW rfl hP.2.2.2.1 ((InclY) ≫ sh ≫ (EDagY).adjoint (InclY)) hsN
    hP.2.2.2.2
  exact a

variable (c₀ : Fine.FineCut Y.d.conjMirror)
  (hv : CellJVacReads Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer)
  (hcab : CellJCable Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer c₀)

/-- **The square of the left product of the host point is fixed by the self-crossing of the lift word read on the
host letters** before the product of the code on the cut range (Lemma 15.17: the diagonal components are even
commutative ideals). -/
def JCutHostComm : Prop :=
  (Structure.RangeFrobenius.carrierL (Y.jCutFrob Dm n h).mul (Y.jHostPoint c₀ n) ⊗ₘ
      Structure.RangeFrobenius.carrierL (Y.jCutFrob Dm n h).mul (Y.jHostPoint c₀ n)) ≫
      (((EDagY).adjoint (InclY) ⊗ₘ (EDagY).adjoint (InclY)) ≫ Y.jLiftCrossW ≫ ((InclY) ⊗ₘ (InclY))) ≫
        (Y.jCutFrob Dm n h).mul =
    (Structure.RangeFrobenius.carrierL (Y.jCutFrob Dm n h).mul (Y.jHostPoint c₀ n) ⊗ₘ
      Structure.RangeFrobenius.carrierL (Y.jCutFrob Dm n h).mul (Y.jHostPoint c₀ n)) ≫ (Y.jCutFrob Dm n h).mul

include hv hcab in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
/-- **The host point gives `JCutPointIdeal`** (Lemma 15.17) when its square is fixed by the self-crossing of the lift
word read on the host letters. -/
theorem jCutPointIdeal_of_hostPoint (hcomm : Y.JCutHostComm Dm n h c₀) : Y.JCutPointIdeal Dm n h := by
  have L := Y.jCutHostPoint_laws Dm n h c₀ hv hcab
  have gN := Y.jCutHostPoint_wordNat Dm n h c₀ hv
  have gu := Y.jHostPoint_pass c₀ n
  have sN := Y.jCutHostShift_wordNat Dm n h c₀
  exact Y.jCutPointIdeal_of_host Dm n h (Y.jHostPoint c₀ n) L.1 L.2.1 L.2.2.1 hcomm (Y.jHostShift c₀ n) L.2.2.2
    gN gu sN

include hv hcab in
/-- **The standard norm and the host point give braided commutative corners** of the code on the cut range
(Lemma 15.17). -/
theorem jCutCornersComm_of_hostPoint (hN : Y.JCutCornerUnitNorm Dm n h hE) (hcomm : Y.JCutHostComm Dm n h c₀) :
    Y.JCutCornersComm Dm n h hE :=
  Y.jCutCornersComm_of_point Dm n h hE hN (Y.jCutPointIdeal_of_hostPoint Dm n h c₀ hv hcab hcomm)

variable (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)

include hv hcab in
/-- **The code on the cut range is braided commutative on the lift word** (Lemma 15.17) from the standard norm at the
corners and the host point. -/
theorem jCutLiftComm_of_hostPoint (hN : Y.JCutCornerUnitNorm Dm n h hE) (hcomm : Y.JCutHostComm Dm n h c₀) :
    Y.JCutLiftComm Dm n h hs hE :=
  Y.jCutLiftComm_of_corners Dm n h hE hs (Y.jCutCornersComm_of_hostPoint Dm n h hE c₀ hv hcab hN hcomm)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
