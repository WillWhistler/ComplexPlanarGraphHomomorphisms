module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyStepOneAt
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCableK
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTdwCopy
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The host comparison of the grade code: the range of its lift word at a position pair (Lemmas 15.17 and 13.27)

See Lemmas 15.17 and 13.27.

* `cellTransport_twCarried_Q`: a map carried by the twisted unitaries from the range of the lift word has as cell
  transport the slot conjugate of the transport of the range;
* `slotConj_Q_of_fam`, `stepOne_Q_of_fam`, `stepOne_grade_Q_at`: **the slot conjugate of the transported range of
  the lift word of a code (the grade code) is the transport, in the chart of all the shores, of the range of the
  realized word of the total-zero lifts of the joint family at the image slots**, read on the coordinates of the cell;
* `grade_cols_eq`, `grade_rows_eq`, `grade_wire_split`: the coordinates of the grade code beside the lift at a pair,
  read in the chart of all the shores;
* `grade_k_read`, `grade_ha_read`, `grade_td_read`, `grade_aq_read`, `grade_rz_read`: the strand passage, the host
  passage (`stepOne_grade_at`), the transported identity of the lift moved past the word (`tdw_copy`) and the range of
  the lift word at a pair, read in the chart of all the shores;
* `grade_strand_of_E`: **the strand form of the host comparison of the grade code** from the comparison of the pair
  passage with the adjoint strand passage on the range of the total-zero lifts beside the range of the lift.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 100000

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.EDagY Notation.EActY Notation.AlphY Notation.RngY Notation.LObjY Notation.RY
  Notation.EWY Notation.YB Notation.PcY Notation.passcY Notation.BBY Notation.UC Notation.WC Notation.FmY Notation.c0Y
  Notation.ExtF Notation.hLY Notation.hWY Notation.TC Notation.uLY Notation.WTF Notation.ActF Notation.SidesF
  Notation.FRealF Notation.LiftF Notation.VacF Notation.BothF Notation.FB Notation.GC Notation.ZC Notation.WL
  Notation.TL Notation.CBaseY Notation.CTY Notation.TZR' Notation.TZL' Notation.TVR' Notation.TVL' Notation.LiftsY_2
  Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.BraidedY Notation.FamY Notation.AWY
  Notation.HostY Notation.BWY Notation.WTY Notation.CRdY Notation.CRY Notation.WAY Notation.TT Notation.TxW Notation.RRc
  Notation.CCc Notation.BXc

variable {c c' : Y.CellSortCode}

open scoped Notation.WuC Notation.ALc Notation.ARc Notation.RHc Notation.FullCY Notation.HFc Notation.LtSc Notation.AXd
  Notation.GAc Notation.HAc Notation.AAc Notation.AQc Notation.CBc Notation.TDc Notation.KXc Notation.FExtY
  Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY Notation.FAlphY Notation.FObjY Notation.FFixY
  Notation.FHutY Notation.FLawY Notation.FBWY Notation.FWAY Notation.UcY Notation.ULY Notation.BTY Notation.FFamY
  Notation.CFamY Notation.KX Notation.EF Notation.EC Notation.crWord Notation.crLetter Notation.LFX Notation.QFX
  Notation.LCX Notation.QCX Notation.PFL Notation.FEDagY Notation.uX Notation.TLX Notation.CWE Notation.RZg Notation.RPg
  Notation.REg Notation.XPg

set_option hygiene false in
local notation "KTg" x:max d:max => (copyTransport Y (copyStrandPassFAdj Y x (cellWordAtPair Y.M Y.O d
  Y.gradeWord))).submatrix (CWE (TLX x ++ TC (GC))) (CWE (TC (GC) ++ TLX x))

open scoped Notation.PJXg

set_option hygiene false in
local notation "TZR'd" => famLiftTwistKR Y.M Y.xfer Y.d Y.O
    (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw Y.h_vv (c0Y)
    (pairSwap Y (cellPair₀ Y) d) Y.lastSlotL d.1 (pairSwap_slot_false Y (cellPair₀ Y) d) (.inr Y.lastSlotL) (.inr d.1)
    rfl rfl
set_option hygiene false in
local notation "TZL'd" => famLiftTwistKL Y.M Y.xfer Y.d Y.O
    (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw Y.h_vv (c0Y)
    (pairSwap Y (cellPair₀ Y) d) Y.lastSlotR d.2 (pairSwap_slot_true Y (cellPair₀ Y) d) (.inl Y.lastSlotR) (.inl d.2)
    rfl rfl

/-- **A map of words carried by the twisted unitaries from the range of the lift word of a code has as cell transport
the slot conjugate of the transport of the range** (Lemma 13.27): the range is actual. -/
theorem cellTransport_twCarried_Q (g : SlotPerm (S.outer.slotCount Y.O.sort)) {cs : Y.CellSortCode}
    (L : Y.CellLiftData cs) {Qg : (WC cs) ⟶ (WC cs)} (h : Y.TwCarried g L.Q.hom.hom Qg.hom.hom) :
    (CTY) Qg.hom = kronConj (Y.O.res.α g) ((CTY) L.Q.hom) := by
  have a := (Y.openedTr_of_act L.Q_act).1
  have b := Y.openedTr_twist_words g a h
  exact (cellTransport_of_openedTr Y b).trans (congrArg (kronConj (Y.O.res.α g)) (cellTransport_of_openedTr Y a).symm)

set_option maxHeartbeats 1600000 in
/-- **The range of the lift word carried by the twisted unitaries from a range of the joint family** (the range part
of `slotConj_of_fam_list`): a slot conjugate of the range, carried by the twisted unitaries, whose realization is the
twisted range of the family. -/
theorem slotConj_Q_of_fam (g : SlotPerm (S.outer.slotCount Y.O.sort)) {cs : Y.CellSortCode} (Ls : Y.CellLiftData cs)
    (P P' : (ExtF).wordObj (TC cs) ⟶ (ExtF).wordObj (TC cs))
    (hP : HomTr ((hWY) (TC cs)) ((hWY) (TC cs)) P.hom ((AlphY).realize Ls.Q.hom.hom).hom)
    (tP : (WTF (TC cs)).U * BimCat.mat P.hom = BimCat.mat P'.hom * (WTF (TC cs)).U) :
    ∃ Qg : (WC cs) ⟶ (WC cs), Y.TwCarried g Ls.Q.hom.hom Qg.hom.hom ∧
      HomTr ((hWY) (TC cs)) ((hWY) (TC cs)) P'.hom ((AlphY).realize Qg.hom.hom).hom := by
  have uS := Y.rincl_sortWire_unitary cs
  obtain ⟨cQ, hQ'⟩ := Detectors.Alpha.carriedPair_of_fam (ExtF) (ExtCY) (hLY) (uLY) (Y.cellLetterTwist g)
    (Y.famCellLetterTwist_heq g) (AlphY) (U := (WC cs).obj) (V := (WC cs).obj) Ls.Q.hom.hom P P' hP tP uS uS
  exact ⟨ObjectProperty.homMk (InducedCategory.homMk ((AlphY).mapOfRealize
      (Detectors.Alpha.transportMap (ExtF) (ExtCY) (hLY) P'))), cQ, hQ'⟩

set_option maxHeartbeats 1600000 in
/-- **The slot conjugate of the transported range of the lift word of a code from a range of the joint family**:
the transport, in the chart of all the shores, of the twisted range, read on the coordinates of the cell. -/
theorem stepOne_Q_of_fam (g : SlotPerm (S.outer.slotCount Y.O.sort)) {cs : Y.CellSortCode} (Ls : Y.CellLiftData cs)
    (P P' : (ExtF).wordObj (TC cs) ⟶ (ExtF).wordObj (TC cs))
    (hP : HomTr ((hWY) (TC cs)) ((hWY) (TC cs)) P.hom ((AlphY).realize Ls.Q.hom.hom).hom)
    (tP : (WTF (TC cs)).U * BimCat.mat P.hom = BimCat.mat P'.hom * (WTF (TC cs)).U) :
    kronConj (Y.O.res.α g) ((CTY) Ls.Q.hom) =
      (copyTransportE Y P').submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TC cs)))
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TC cs))) :=
  (Y.slotConj_Q_of_fam g Ls P P' hP tP).elim fun Qg h =>
    (Y.cellTransport_twCarried_Q g Ls h.1).symm.trans (Y.cellTransport_of_famTr Qg.hom P' h.2)

set_option maxHeartbeats 17000000 in
/-- **`stepOne_Q_of_fam` for the grade code at the slot exchange of the pair of the cell with a position pair `d`**
(Lemmas 15.17 and 13.27): the `α`-conjugate of the transported range of the lift word of the grade code is the
transport of the range of the realized word of the total-zero lifts at the slots of `d`. -/
theorem stepOne_grade_Q_at (d : PositionPair S.outer Y.O) (x : Bool)
    (Hd : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses) :
    kronConj (Y.O.res.α (pairSwap Y (cellPair₀ Y) d)) ((CTY) (Y.gradeLiftData Hd).Q.hom) =
      (copyTransportE Y ((FB).pairRange (.inl (.inr d.1)) (.inl (.inl d.2)))).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TC (GC))))
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TC (GC)))) := by
  have tP := famBothRange_twistZ Y.M Y.xfer Y.d Y.O
    (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
    (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv (c0Y) Y.lxfer (pairSwap Y (cellPair₀ Y) d) Y.lastSlotL
    d.1 Y.lastSlotR d.2 (TZR'd) (TZL'd)
  exact Y.stepOne_Q_of_fam (pairSwap Y (cellPair₀ Y) d) (Y.gradeLiftData Hd) _ _ (Y.gradeLiftQ_both Hd) tP

end RNatCell

end SymPlGH.Evaluation.Odd.Record
