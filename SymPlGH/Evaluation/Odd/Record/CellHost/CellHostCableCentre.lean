module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyStepOneAt
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCableGrade
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeCentreCores
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The host comparison of the code of the centre: its strand form at a position pair (Lemmas 15.17 and 13.27)

See Lemmas 15.17 and 13.27.

The statements of `CellHostCableGrade` for the code of the centre with its lift data (`centreLiftData`), the vacuum
lifts of the joint family in place of the total-zero lifts:

* `stepOne_vac_Q`, `stepOne_vac_Q_at`: the slot conjugate of the transported range of the lift word;
* `centre_cols_eq`, `centre_rows_eq`, `centre_wire_split`, `centre_k_read`, `centre_ha_read`, `centre_td_read`,
  `centre_aq_read`, `centre_rz_read`: the readings in the chart of all the shores;
* `centre_strand_of_E`: **the strand form of the host comparison of the code of the centre**.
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
  Notation.FRealF Notation.LiftF Notation.VacF Notation.BothF Notation.FB SymPlGH.Evaluation.Odd.Record.Notation.GC
  Notation.ZC Notation.WL Notation.TL Notation.CBaseY Notation.CTY Notation.TZR' Notation.TZL' Notation.TVR'
  Notation.TVL' Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.BraidedY
  Notation.FamY Notation.AWY Notation.HostY Notation.BWY Notation.WTY Notation.CRdY Notation.CRY Notation.WAY
  Notation.TT Notation.TxW Notation.RRc Notation.CCc Notation.BXc

variable {c c' : Y.CellSortCode}

open scoped Notation.WuC Notation.ALc Notation.ARc Notation.RHc Notation.FullCY Notation.HFc Notation.LtSc Notation.AXd
  Notation.GAc Notation.HAc Notation.AAc Notation.AQc Notation.CBc Notation.TDc Notation.KXc Notation.FExtY
  Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY Notation.FAlphY Notation.FObjY Notation.FFixY
  Notation.FHutY Notation.FLawY Notation.FBWY Notation.FWAY Notation.UcY Notation.ULY Notation.BTY Notation.FFamY
  Notation.CFamY Notation.KX Notation.EF Notation.EC Notation.crWord Notation.crLetter Notation.LFX Notation.QFX
  Notation.LCX Notation.QCX Notation.PFL Notation.FEDagY Notation.uX Notation.TLX Notation.CWE Notation.RZg_RPg_etc

set_option hygiene false in
local notation "KTg" x:max d:max => (copyTransport Y (copyStrandPassFAdj Y x (cellWordAtPair Y.M Y.O d
  (ZC).U))).submatrix (CWE (TLX x ++ TC (ZC))) (CWE (TC (ZC) ++ TLX x))

open scoped Notation.PJXg

set_option hygiene false in
local notation "TVR'd" => famVacLiftTwistR Y.M Y.xfer Y.d Y.O
    (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw Y.h_vv (c0Y)
    (pairSwap Y (cellPair₀ Y) d) Y.lastSlotL d.1 (pairSwap_slot_false Y (cellPair₀ Y) d) (.inr Y.lastSlotL) (.inr d.1)
    rfl rfl
set_option hygiene false in
local notation "TVL'd" => famVacLiftTwistL Y.M Y.xfer Y.d Y.O
    (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw Y.h_vv (c0Y)
    (pairSwap Y (cellPair₀ Y) d) Y.lastSlotR d.2 (pairSwap_slot_true Y (cellPair₀ Y) d) (.inl Y.lastSlotR) (.inl d.2)
    rfl rfl

/-- The identity of the word of the two vacuum lifts is natural for the passages of the code of the centre. -/
theorem centre_hn (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) :
    ∀ β, ObjNatural (((Y.cellCodeFamily).pairLetters (.inl true) (.inl false)) (.inl β))
      ((Y.centreSortCode Hz).Pw.pass β) (𝟙 (Y.liftPairWord (.inl true) (.inl false))) :=
  fun β => ObjNatural.congr rfl (Y.centrePass_eq_liftPair β).symm (ObjNatural.id _)

/-- Lift data with the same lifts and realizations have the same range of the lift word. -/
theorem liftQ_congr {cs : Y.CellSortCode} {Ls Ls' : Y.CellLiftData cs} {a b : Bool ⊕ Bool}
    (K₀ : Y.liftPairWord a b ⟶ UC cs) (ha : Ls.a = a) (hb : Ls.b = b) (hK : HEq Ls.K K₀) (ha' : Ls'.a = a)
    (hb' : Ls'.b = b) (hK' : HEq Ls'.K K₀) : Ls.Q = Ls'.Q := by
  have key : ∀ {a b a' b' : Bool ⊕ Bool} (K : Y.liftPairWord a b ⟶ UC cs) (K' : Y.liftPairWord a' b' ⟶ UC cs),
      a = a' → b = b' → HEq K K' → Y.liftRangeOf K = Y.liftRangeOf K' := by
    intro a b a' b' K K' h₁ h₂ h₃
    subst h₁ h₂
    cases h₃
    rfl
  exact (CellLiftData.Q_eq_rangeOf Y Ls).trans ((key Ls.K Ls'.K (ha.trans ha'.symm) (hb.trans hb'.symm)
    (hK.trans hK'.symm)).trans (CellLiftData.Q_eq_rangeOf Y Ls').symm)

set_option maxHeartbeats 1600000 in
/-- `stepOne_Q_of_fam` for lift data with the same lifts and realizations as the lift data of the range of the
family. -/
theorem stepOne_Q_of_fam_congr (g : SlotPerm (S.outer.slotCount Y.O.sort)) {cs : Y.CellSortCode}
    (Ls Ls' : Y.CellLiftData cs) (P P' : (ExtF).wordObj (TC cs) ⟶ (ExtF).wordObj (TC cs))
    (hP : HomTr ((hWY) (TC cs)) ((hWY) (TC cs)) P.hom ((AlphY).realize Ls.Q.hom.hom).hom)
    (tP : (WTF (TC cs)).U * BimCat.mat P.hom = BimCat.mat P'.hom * (WTF (TC cs)).U)
    {a b : Bool ⊕ Bool} (K₀ : Y.liftPairWord a b ⟶ UC cs) (ha : Ls.a = a) (hb : Ls.b = b) (hK : HEq Ls.K K₀)
    (ha' : Ls'.a = a) (hb' : Ls'.b = b) (hK' : HEq Ls'.K K₀) :
    kronConj (Y.O.res.α g) ((CTY) Ls'.Q.hom) =
      (copyTransportE Y P').submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TC cs)))
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TC cs))) :=
  (congrArg (fun Q : (WC cs) ⟶ (WC cs) => kronConj (Y.O.res.α g) ((CTY) Q.hom))
    (Y.liftQ_congr K₀ ha hb hK ha' hb' hK')).symm.trans (Y.stepOne_Q_of_fam g Ls P P' hP tP)

set_option maxHeartbeats 1600000 in
/-- **`stepOne_Q_of_fam` for the code of the centre at the slot exchange of the pair of the cell with a position pair
`d`** (Lemmas 15.17 and 13.27): the `α`-conjugate of the transported range of the lift word of the code of the
centre is the transport of the range of the realized word of the vacuum lifts at the slots of `d`. -/
theorem stepOne_vac_Q_at (d : PositionPair S.outer Y.O) (x : Bool)
    (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) :
    kronConj (Y.O.res.α (pairSwap Y (cellPair₀ Y) d)) ((CTY) (Y.centreLiftData Hz).Q.hom) =
      (copyTransportE Y ((FB).pairRange (.inr (.inr d.1)) (.inr (.inl d.2)))).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TC (ZC))))
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TC (ZC)))) := by
  have tP := famBothRange_twistV Y.M Y.xfer Y.d Y.O
    (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
    (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv (c0Y) Y.lxfer (pairSwap Y (cellPair₀ Y) d) Y.lastSlotL
    d.1 Y.lastSlotR d.2 (TVR'd) (TVL'd)
  exact Y.stepOne_Q_of_fam_congr (pairSwap Y (cellPair₀ Y) d) _ (Y.centreLiftData Hz) _ _
    (Y.centreLiftQ_both Hz (Y.centre_hn Hz)) tP (a := .inl true) (b := .inl false)
    (𝟙 _ ≫ (Y.sortIota (ZC)).hom) rfl rfl (heq_of_eq rfl) rfl rfl
    (heq_of_eq rfl)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
