module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedNatural
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHostAction
public import SymPlGH.Evaluation.Odd.Codes.CopyRowAction
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegsB2
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJPassB2
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartConjLift
public import SymPlGH.Evaluation.Odd.Record.Cell.CellProbeClosed
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireBaseNatWhole
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLetterPassesWhole
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The reading of the turned action of the centre is natural for the new codes (Lemma 15.17)

Section 15 (the structural maps lift naturally for the passages of the extra words),
Lemma 15.17 (the passage of a new code through an opened word), Section 15 (B2: the anchors of the
units and the seed are transparent), Lemma 15.16 (the projection rule).

The realization of the turned action `centreTurn e = (e ▷ Wᵛ) ≫ pass ≫ legR(ι ≫ χ)` carries its slot conjugates
(`conjNatE_centreTurn`): the projection by the projection rule, the passage of the host through `Wᵛ` by B2 at the cut
passages of the uncut host code (whose projection is the identity), the inclusion of the vacuum letters and the chart of
the host letters by B2, the leg by its composites, whiskerings and unitors. So for every new code realized at the pair
of slots with its bridge, its cut crossing squares the realization (`cutSquare_of_conjNatE`), and the reading at the
opened words is natural for the cables of the code (`rhat_cable_natural`, compressed from the cut passages). This
discharges the naturality `hnew` of `centreHeadAct_hActZ` (`centreTurn_hnew`): the action square of the centre and the
naturality of its slices for the pair passages from the realized codes and their bridges
(`centreHeadAct_hActZ_of_bridges`, `centreHeadAct_slices_natural_of_bridges`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.AlphY Notation.HostY Notation.BraidedY Notation.ιP

/-- A map of words equal to a map whose realization carries its slot conjugates carries them. -/
theorem conjNatE_of_hom_eq {U V : Detectors.Alpha.AWords (LObjY)} {f g : U ⟶ V} (h : f = g)
    (hg : ConjNatE (Y := Y) ((AlphY).realize g.hom)) : ConjNatE (Y := Y) ((AlphY).realize f.hom) :=
  h ▸ hg

set_option maxHeartbeats 1000000 in
/-- **The cut passage of the uncut host through `Wᵛ` is the passage of the host**: the projection of the uncut host
code is the identity. -/
theorem cellPassMap_whole_wv :
    cellPassMap Y (hostLetterPassesWhole Y) true = (BraidedY).hostDetector.pass (cellWv Y) := by
  refine InducedCategory.hom_ext ?_
  exact (congrArg (· ≫ ((BraidedY).hostDetector.pass (cellWv Y)).hom)
    (MonoidalCategory.id_whiskerRight _ _)).trans (Category.id_comp _)

set_option maxHeartbeats 1000000 in
/-- **The passage of the host through `Wᵛ` carries its slot conjugates** (B2 at the cut passages of the uncut host
code, Section 15). -/
theorem conjNatE_hostPassWv :
    ConjNatE (Y := Y) ((AlphY).realize ((BraidedY).hostDetector.pass (cellWv Y)).hom) := by
  have h1 := cellPassMap_actual Y (wholeHostCode Y) (hostLetterPassesWhole Y) true
  have h2 := conjLift_wholePass Y true
  have h3 := conjNatE_of_conjLift h1 h2
  exact conjNatE_of_hom_eq Y (U := (HostY).obj ⊗ cellWv Y) (V := cellWv Y ⊗ (HostY).obj)
    (cellPassMap_whole_wv Y).symm h3

/-- **The uncut chart of the twisted vacuum carries its slot conjugates** (B2 at the inclusion of the vacuum letters
and at the chart of the host letters). -/
theorem conjNatE_hostChartU : ConjNatE (Y := Y) ((AlphY).realize (hostChartU Y).hom) :=
  conjNatE_homComp _ _ (conjNatE_of_conjLift (cellHostIncl_actual_Y Y) (conjLift_hostIncl (Y := Y)))
    (conjNatE_of_conjLift (jHostChartL_actual Y) (conjLift_jHostChartL (jHostChartL_actual Y)))

/-- **The turned action of the centre carries its slot conjugates** (Section 15). -/
theorem conjNatE_centreTurn {e : (HostY).obj ⟶ (HostY).obj} (he : e.hom ∈ (EActY).actual) (hee : e ≫ e = e) :
    ConjNatE (Y := Y) ((AlphY).realize (centreTurn Y e).hom) := by
  have hidem : e.hom ≫ e.hom = e.hom := congrArg (fun f => f.hom) hee
  exact conjNatE_homComp _ _ (conjNatE_homWhiskerRight e (cellWv Y) (conjNatE_realize_idem he hidem))
    (conjNatE_homComp _ _ (conjNatE_hostPassWv Y) (conjNatE_cellLegR (conjNatE_hostChartU Y)))

variable {Y}

/-- **The reading of an actual map at the opened words is natural for the cables of a new code** (Lemma 15.17), from
the square of its realization with the cut crossing of the code: the reading is natural for the cut passages, and
compressed by the isometry of the code. -/
theorem rhat_cable_natural {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual)
    {Os : OpenedCode S} (Xs : RealizedCode (onePairRead Y) Os)
    (sq : (kPairRead Y).beside ((onePairRead Y).wire Xs.l) (Y.realizeWire g) ≫
        (kPairRead Y).place (Xs.cutCab (WireTree.ofList ((AlphY).rword W))) =
      (kPairRead Y).place (Xs.cutCab (WireTree.ofList ((AlphY).rword U))) ≫
        (kPairRead Y).beside' ((onePairRead Y).wire Xs.l) (Y.realizeWire g)) :
    OnePassHom (Os.cable (keptWord Y U)) (Os.cable (keptWord Y W)) (rhat Y g) := by
  have h0 := rhat_cutNatural hg Xs sq
  rw [successiveCarrierPassage_cut_out (pins_keep Os), successiveCarrierPassage_cut_out (pins_keep Os)] at h0
  have h := h0.compress Os.emb Os.embIso
  rw [← openedCable_eq_pins, ← openedCable_eq_pins, ← Os.cable_eq_compress _ (wireKept_kept _),
    ← Os.cable_eq_compress _ (wireKept_kept _)] at h
  exact h

variable {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt)

/-- **The reading of the turned action of the centre is natural for the cables of the new codes** (Lemma 15.17): for new
codes realized at the pair of slots with their bridges. -/
theorem centreTurn_hnew (Xr : ∀ t, RealizedCode (onePairRead Y) (Dt t)) (hbr : ∀ t, RealizedBridge Y (Xr t))
    {e : (HostY).obj ⟶ (HostY).obj} (he : e.hom ∈ (EActY).actual) (hee : e ≫ e = e) (s : RNatSort) :
    OnePassHom ((Dt s).cable (keptWord Y ((HostY).obj ⊗ cellWv Y))) ((Dt s).cable (keptWord Y (cellWv Y)))
      (rhat Y (centreTurn Y e)) :=
  rhat_cable_natural (centreTurn_actual Y he) (Xr s)
    (cutSquare_of_conjNatE (Xr s) (centreTurn_actual Y he) (conjNatE_centreTurn Y he hee) (hbr s))

/-- **The action square `hActZ` of the centre at the cell from the realized codes** (Lemma 15.17). -/
theorem centreHeadAct_hActZ_of_bridges (M : pair.ShoreMatrices C finite S.charts)
    (hV : ∀ t m, (Dt t).passV m = restrictProbePassage (srcMat D m) ((Dt t).passW m))
    (Xr : ∀ t, RealizedCode (onePairRead Y) (Dt t)) (hbr : ∀ t, RealizedBridge Y (Xr t))
    (hw : (Dt RNatSort.centre).word = keptWord Y (HostY).obj) (κ : ℂ)
    {e : (HostY).obj ⟶ (HostY).obj} (he : e.hom ∈ (EActY).actual) (hee : e ≫ e = e) :
    ∀ j t, PassReaderNatural ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass t)
      ((openedCodeOpening Dt L RNatSort.centre).cable t) (centreHeadAct hw κ e j) :=
  centreHeadAct_hActZ L M hV hw κ he (centreTurn_hnew Xr hbr he hee)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
