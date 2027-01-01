module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellHostStrandRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellHostStrandCentreE
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCableCentreKF
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTdwCopy
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The host comparison of the code of the centre through the strand of the test, read in the chart of all the shores
(Lemma 15.17)

See Lemmas 15.16 and 15.17. At the cell of a support pair, for the code of the centre with its lift data and the strand
of the test of a side `b` (the square of the probe `A`, its copy `Z` at the pair of the cell, the carried strand of
the test and the total-zero pair `P_DD`):

* `testCentre_cols_eq`, `testCentre_rows_eq`, `testCentre_wire_split`, `testCentre_wire_comp`: the coordinates in
  the chart of all the shores;
* `testCentre_k_read`, `testCentre_ha_read`, `testCentre_aq_read`, `testCentre_td_read`, `testCentre_rz_read`: the
  readings of `K`, `H`, `A_Q`, `D` and `A_Q D` in the chart;
* `testCentre_strand_of_E`: **`K (A_Q D) = H (A_Q D)` at every pair**, from `testCentre_K`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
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
  Notation.FRealF Notation.LiftF Notation.VacF Notation.BothF Notation.FB Notation.WL
  Notation.TL Notation.CBaseY Notation.CTY Notation.LiftsY_2
  Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.BraidedY Notation.FamY Notation.AWY
  Notation.HostY Notation.BWY Notation.WTY Notation.CRdY Notation.CRY Notation.WAY Notation.FExtY
  Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY Notation.FAlphY Notation.FObjY Notation.FFixY
  Notation.FHutY Notation.FLawY Notation.FBWY Notation.FWAY Notation.CWE Notation.WuC Notation.ALc Notation.ARc
  Notation.AXd Notation.FEDagY Notation.ZC Notation.FVF Notation.FEWY

variable (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) (b : Bool)

set_option hygiene false in
local notation "TLA" => TL ((AlphY).rword (Y.twoLetterWord b))
set_option hygiene false in
local notation "ZA" => Y.copyTestWord b
set_option hygiene false in
local notation "eA" => copyBaseEquiv Y (cellPair₀ Y) (Y.twoLetterWord b)
set_option hygiene false in
local notation "JT" => (Y.copyTestIncl b ≫ (FAlphY).rincl (Y.copyTestWord b))
set_option hygiene false in
local notation "RH" => (Equiv.prodAssoc _ _ _).symm.trans (Y.strandRRc (ZC) (Y.twoLetterWord b))
set_option hygiene false in
local notation "CC" => Y.strandCCc (ZC) (Y.twoLetterWord b)
set_option hygiene false in
local notation "TxA" => ((RY).evalTree (WireTree.ofList ((AlphY).rword (Y.twoLetterWord b)))).obj
set_option hygiene false in
local notation "XPT" d:max => (copyTransportE Y (((ExtF).appendIso (TC (ZC)) (TLA)).hom ≫
  (FB).pairRealPass (.inr (.inr d.1)) (.inr (.inl d.2)) (TLA) ≫ ((ExtF).appendIso (TLA) (TC (ZC))).inv)).submatrix
  (CWE (TLA ++ TC (ZC))) (CWE (TC (ZC) ++ TLA))
set_option hygiene false in
local notation "KTT" d:max => (copyTransport Y ((Detectors.Alpha.AWords.dagger (FEDagY) (FObjY)).adjoint
  (Y.copyTestPass b (copyWordAt Y d (ZC).U)))).submatrix (CWE (TLA ++ TC (ZC))) (CWE (TC (ZC) ++ TLA))
set_option hygiene false in
local notation "RPT" d:max => (copyTransportE Y (((ExtF).appendIso (TC (ZC)) (TLA)).hom ≫
  ((FB).pairRange (.inr (.inr d.1)) (.inr (.inl d.2)) ⊗ₘ 𝟙 ((ExtF).wordObj (TLA))) ≫
  ((ExtF).appendIso (TC (ZC)) (TLA)).inv)).submatrix (CWE (TC (ZC) ++ TLA)) (CWE (TC (ZC) ++ TLA))
set_option hygiene false in
local notation "RET" => (copyTransportE Y (((ExtF).appendIso (TC (ZC)) (TLA)).hom ≫
  (𝟙 ((ExtF).wordObj (TC (ZC))) ⊗ₘ ((FEDagY).adjoint (JT) ≫ JT)) ≫
  ((ExtF).appendIso (TC (ZC)) (TLA)).inv)).submatrix (CWE (TC (ZC) ++ TLA)) (CWE (TC (ZC) ++ TLA))
set_option hygiene false in
local notation "RZT" d:max => (copyTransportE Y (((ExtF).appendIso (TC (ZC)) (TLA)).hom ≫
  ((FB).pairRange (.inr (.inr d.1)) (.inr (.inl d.2)) ⊗ₘ ((FEDagY).adjoint (JT) ≫ JT)) ≫
  ((ExtF).appendIso (TC (ZC)) (TLA)).inv)).submatrix (CWE (TC (ZC) ++ TLA)) (CWE (TC (ZC) ++ TLA))

section Coords

variable (d : PositionPair S.outer Y.O)

set_option maxHeartbeats 8000000 in
/-- The coordinates of the centre code beside the square of the probe at a pair, through the copy of the code word,
are the coordinates of the code beside the square read in the chart of all the shores. -/
theorem testCentre_cols_eq :
    ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d (ZC).U).symm.prodCongr (eA).symm)).trans
      ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y (copyWordAt Y d (ZC).U) ZA).symm) =
    (RH).trans (CWE (TC (ZC) ++ TLA)) := by
  cases b <;> exact Equiv.ext fun _ => rfl

set_option maxHeartbeats 8000000 in
/-- The coordinates of the square of the probe beside the centre code at a pair, read in the chart of all the
shores. -/
theorem testCentre_rows_eq :
    copyRowsAt Y ZA (copyWordAt Y d (ZC).U) eA (copyBaseEquiv Y d (ZC).U) = (CC).trans (CWE (TLA ++ TC (ZC))) := by
  cases b <;> exact Equiv.ext fun _ => rfl

set_option maxHeartbeats 8000000 in
/-- **The adjoint of the read carried strand of the test through the centre word at a pair, read in the chart of all
the shores.** -/
theorem testCentre_k_read :
    Y.strandHostK (ZC) ZA (eA) (Y.copyTestPass b) d = (KTT d).submatrix (CC) (RH) := by
  have h1 := adj_read_eq (Y.testCopyTransport_adj b (copyWordAt Y d (ZC).U))
    ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y (copyWordAt Y d (ZC).U) ZA).symm)
    ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y ZA (copyWordAt Y d (ZC).U)).symm)
    ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d (ZC).U).symm.prodCongr (eA).symm))
    ((Equiv.refl (Fin Y.O.k)).prodCongr ((eA).symm.prodCongr (copyBaseEquiv Y d (ZC).U).symm))
    (⇑(copyRowsAt Y ZA (copyWordAt Y d (ZC).U) (eA) (copyBaseEquiv Y d (ZC).U)))
    (⇑(((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d (ZC).U).symm.prodCongr (eA).symm)).trans
      ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y (copyWordAt Y d (ZC).U) ZA).symm)))
    (funext fun _ => rfl) (funext fun _ => rfl)
  have h2 := sub_trans_eq (copyTransport Y ((Detectors.Alpha.AWords.dagger (FEDagY) (FObjY)).adjoint
    (Y.copyTestPass b (copyWordAt Y d (ZC).U)))) (Y.testCentre_rows_eq Hz b d) (Y.testCentre_cols_eq Hz b d)
  kernel_exact h1.trans h2

set_option maxHeartbeats 8000000 in
/-- **The host passage of the centre code through the square of the probe at a pair, read in the chart of all the
shores** (`stepOne_vac_at`). -/
theorem testCentre_ha_read :
    Y.strandHostHA (AXd d) (Y.centreLiftData Hz) (Y.twoLetterWord b) = (XPT d).submatrix (CC) (RH) := by
  have st := Y.kronU_transfer (pairSwap Y (cellPair₀ Y) d) (L' := Y.centreLiftData Hz)
    (WireTree.ofList ((AlphY).rword (Y.twoLetterWord b)))
    (Y.stepOne_vac_at d Hz _ ((AlphY).rword (Y.twoLetterWord b)) (Y.centreLiftQ_both Hz (Y.centre_hn Hz))
      (Y.centreLiftU_both_list Hz (Y.centre_hn Hz) _)) (a := .inl true) (b := .inl false)
    (𝟙 _ ≫ (Y.sortIota (ZC)).hom) rfl rfl (heq_of_eq rfl) rfl rfl (heq_of_eq rfl)
  have hf := form_eq_submatrix ((CTY) ((Y.centreLiftData Hz).U (WireTree.ofList ((AlphY).rword
    (Y.twoLetterWord b)))).hom) (CC) (Y.strandRRc (ZC) (Y.twoLetterWord b)) (Equiv.prodAssoc _ _ _).symm
  have kc := kron_conj_submatrix (AXd d) ((CTY) ((Y.centreLiftData Hz).U (WireTree.ofList ((AlphY).rword
    (Y.twoLetterWord b)))).hom) _ _ (CC) (RH) (fun _ => rfl) (fun _ => rfl)
  have ex := congrArg (fun g => kronConj (Y.O.res.α g) ((CTY) ((Y.centreLiftData Hz).U (WireTree.ofList
    ((AlphY).rword (Y.twoLetterWord b)))).hom)) (Y.cellExch_eq_pairSwap' d)
  exact (congrArg (fun M => (ALc (AXd d) (Fine.wordTy (YB) ((CBaseY) (Y.twoLetterWord b)) × WuC (ZC))) * M *
    (ARc (AXd d) (WuC (ZC) × Fine.wordTy (YB) ((CBaseY) (Y.twoLetterWord b))))) hf).trans
    (kc.trans (congrArg (fun M => M.submatrix (CC) (RH)) (ex.trans st)))

end Coords

set_option maxHeartbeats 8000000 in
/-- The coordinates of the words in the wire of the centre code and of the square of the probe, read in the chart of
all the shores, split as the coordinates of the two words. -/
theorem testCentre_wire_split (z : Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj (TC (ZC) ++ TLA)))) :
    (FWAY) (TC (ZC)) (TLA) (Y.copyWireEquiv (TC (ZC) ++ TLA) z) =
      (Y.copyWireEquiv (TC (ZC)) ((WAY) (TC (ZC)) (TLA) z).1,
        Y.copyWireEquiv (TLA) ((WAY) (TC (ZC)) (TLA) z).2) := by
  cases b <;> rfl

set_option maxHeartbeats 8000000 in
/-- The coordinates of the words in the wire of the centre code and of the square of the probe, as a composite of
reindexings. -/
theorem testCentre_wire_comp :
    (Prod.map id ((FWAY) (TC (ZC)) (TLA)).symm) ∘
      (⇑((Equiv.refl (Fin Y.O.k)).prodCongr (((Y.copyWireEquiv (TC (ZC))).prodCongr (Y.copyWireEquiv (TLA))))) ∘
        ⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) (TC (ZC)) (TLA)))) = ⇑(CWE (TC (ZC) ++ TLA)) :=
  funext fun p => Prod.ext rfl ((Equiv.symm_apply_eq _).2 (Y.testCentre_wire_split Hz b p.2).symm)

section Coords2

variable (d : PositionPair S.outer Y.O)

set_option maxHeartbeats 8000000 in
/-- **The transported range of the lift word of the centre code beside the square of the probe at a pair, read in the
chart of all the shores** (`stepOne_vac_Q_at`). -/
theorem testCentre_aq_read :
    Y.strandHostAQ (AXd d) (Y.centreLiftData Hz) (Y.twoLetterWord b) = (RPT d).submatrix (RH) (RH) := by
  have k1 := kron_conj_submatrix (AXd d) ((CTY) ((Y.centreLiftData Hz).Q.hom ▷ TxA)) _ _ (RH) (RH)
    (fun _ => rfl) (fun _ => rfl)
  have k2 := cellTransport_whiskerRight_reix Y (Y.centreLiftData Hz).Q.hom (TxA)
    (cellTransport_id_wire Y ((RY).evalTree (WireTree.ofList ((AlphY).rword (Y.twoLetterWord b)))).property)
  have k5 := (congrArg (fun g => kronConj (Y.O.res.α g) ((CTY) (Y.centreLiftData Hz).Q.hom))
    (Y.cellExch_eq_pairSwap' d)).trans (Y.stepOne_vac_Q_at d b Hz)
  have k3 := congrArg (kronConj (AXd d)) k2
  have k4 := kronConj_reix_owr (AXd d) ((CTY) (Y.centreLiftData Hz).Q.hom)
    ((WAY) ((AlphY).rword ((RY).wire (Y.sortList (ZC))).obj) ((AlphY).rword (TxA)))
    ((WAY) ((AlphY).rword ((RY).wire (Y.sortList (ZC))).obj) ((AlphY).rword (TxA)))
  have lhs := k1.trans (congrArg (fun M => M.submatrix (RH) (RH))
    (k3.trans (k4.trans (congrArg (fun M => reix
      ((WAY) ((AlphY).rword ((RY).wire (Y.sortList (ZC))).obj) ((AlphY).rword (TxA)))
      ((WAY) ((AlphY).rword ((RY).wire (Y.sortList (ZC))).obj) ((AlphY).rword (TxA)))
      (openWhiskerRight _ M)) k5))))
  refine lhs.trans ?_
  have k6 := copyTransportE_appendIso_tensorHom Y ((FB).pairRange (.inr (.inr d.1)) (.inr (.inl d.2)))
    (𝟙 ((FExtY).wordObj (TLA)))
  have k7 : copyTransportE Y (𝟙 ((FExtY).wordObj (TLA))) = 1 :=
    copyTransportE_id_of_coiso Y (copy_wordObj_coiso Y _)
  have k9 := eq_of_one_mul' k6 ((congrArg (Fine.ltensor Y.O.res (PcY) ((FBWY) ((FExtY).wordObj (TC (ZC))))) k7).trans
    (ltensor_one_cell Y _))
  have k10 := rtensor_sub_eq_owr ((FBWY) ((FExtY).wordObj (TLA)))
    (copyTransportE Y ((FB).pairRange (.inr (.inr d.1)) (.inr (.inl d.2)))) (Y.copyWireEquiv (TC (ZC)))
    (Y.copyWireEquiv (TLA))
  have hs := Y.testCentre_wire_comp Hz b
  have e1 := sub_fun_eq (copyTransportE Y (((FExtY).appendIso (TC (ZC)) (TLA)).hom ≫
      ((FB).pairRange (.inr (.inr d.1)) (.inr (.inl d.2)) ⊗ₘ 𝟙 ((FExtY).wordObj (TLA))) ≫
      ((FExtY).appendIso (TC (ZC)) (TLA)).inv)) hs.symm hs.symm
  have e3 := sub_congr' (sub_congr' k9 (⇑((Equiv.refl (Fin Y.O.k)).prodCongr
    (((Y.copyWireEquiv (TC (ZC))).prodCongr (Y.copyWireEquiv (TLA))))))
    (⇑((Equiv.refl (Fin Y.O.k)).prodCongr (((Y.copyWireEquiv (TC (ZC))).prodCongr (Y.copyWireEquiv (TLA)))))))
    (⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) (TC (ZC)) (TLA))))
    (⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) (TC (ZC)) (TLA))))
  have e4 := sub_congr' k10 (⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) (TC (ZC)) (TLA))))
    (⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) (TC (ZC)) (TLA))))
  exact sub_congr' (e1.trans ((Matrix.submatrix_submatrix _ _ _ _ _).symm.trans
    ((Matrix.submatrix_submatrix _ _ _ _ _).symm.trans (e3.trans e4)))).symm (RH) (RH)

set_option maxHeartbeats 8000000 in
/-- **The transported total-zero pair of the test moved past the centre word at a pair, read in the chart of all the
shores** (the realized pair is `J^* J`, `testCentre_cut_realize`). -/
theorem testCentre_td_read :
    Y.strandHostTD (ZC) (eA) (Y.copyTestCut b) d = (RET).submatrix (RH) (RH) := by
  have e4 := copyTransportE_appendIso_tensorHom Y (𝟙 ((FExtY).wordObj ((FAlphY).rword (copyWordAt Y d (ZC).U))))
    ((FAlphY).realize (Y.copyTestCut b).hom)
  have e5 : copyTransportE Y (𝟙 ((FExtY).wordObj ((FAlphY).rword (copyWordAt Y d (ZC).U)))) = 1 :=
    copyTransportE_id_of_coiso Y (copy_wordObj_coiso Y _)
  have e7 : Fine.rtensor ((FBWY) ((FExtY).wordObj ((FAlphY).rword ZA)))
      (copyTransportE Y (𝟙 ((FExtY).wordObj ((FAlphY).rword (copyWordAt Y d (ZC).U))))) = 1 :=
    (congrArg (Fine.rtensor ((FBWY) ((FExtY).wordObj ((FAlphY).rword ZA)))) e5).trans
      ((Fine.rtensor_eq_rtensorMat _ _).trans Fine.rtensorMat_one)
  have hL := ltensor_eq_ltensorMat Y ((FBWY) ((FExtY).wordObj ((FAlphY).rword (copyWordAt Y d (ZC).U))))
    (copyTransportE Y ((FAlphY).realize (Y.copyTestCut b).hom))
  have k := congrArg (fun M => M.submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr
      ((copyBaseEquiv Y d (ZC).U).symm.prodCongr (eA).symm))
      ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d (ZC).U).symm.prodCongr (eA).symm)))
    (e4.trans ((congrArg (fun M => Fine.ltensor Y.O.res (PcY)
      ((FBWY) ((FExtY).wordObj ((FAlphY).rword (copyWordAt Y d (ZC).U))))
      (copyTransportE Y ((FAlphY).realize (Y.copyTestCut b).hom)) * M) e7).trans ((Matrix.mul_one _).trans hL)))
  have k1 := (Matrix.submatrix_submatrix _ _ _ _ _).symm.trans k
  have hc := congrArg DFunLike.coe (Y.testCentre_cols_eq Hz b d)
  have k2 := congrArg₂ (fun r c' => (copyTransportE Y (((FExtY).appendIso ((FAlphY).rword (copyWordAt Y d (ZC).U))
      ((FAlphY).rword ZA)).hom ≫ (𝟙 ((FExtY).wordObj ((FAlphY).rword (copyWordAt Y d (ZC).U))) ⊗ₘ
        (FAlphY).realize (Y.copyTestCut b).hom) ≫ ((FExtY).appendIso ((FAlphY).rword (copyWordAt Y d (ZC).U))
          ((FAlphY).rword ZA)).inv)).submatrix r c') hc hc
  have hr := congrArg (fun E => (copyTransportE Y (((FExtY).appendIso ((FAlphY).rword (copyWordAt Y d (ZC).U))
      ((FAlphY).rword ZA)).hom ≫ (𝟙 ((FExtY).wordObj ((FAlphY).rword (copyWordAt Y d (ZC).U))) ⊗ₘ E) ≫
        ((FExtY).appendIso ((FAlphY).rword (copyWordAt Y d (ZC).U)) ((FAlphY).rword ZA)).inv)).submatrix
      (CWE (TC (ZC) ++ TLA)) (CWE (TC (ZC) ++ TLA))) (Y.testCentre_cut_realize b)
  have k3 := k1.symm.trans (k2.trans ((Matrix.submatrix_submatrix _ _ _ _ _).symm.trans
    (congrArg (fun M => M.submatrix (RH) (RH)) hr)))
  kernel_exact k3

set_option maxHeartbeats 8000000 in
/-- **The range of the lift word of the centre code beside the square of the probe, after the transported total-zero
pair moved past the word, at a pair, read in the chart of all the shores.** -/
theorem testCentre_rz_read :
    Y.strandHostAQ (AXd d) (Y.centreLiftData Hz) (Y.twoLetterWord b) * Y.strandHostTD (ZC) (eA) (Y.copyTestCut b) d =
      (RZT d).submatrix (RH) (RH) := by
  have a := Y.testCentre_aq_read Hz b d
  have t := Y.testCentre_td_read Hz b d
  have e := appendConj_tensor_comp ((ExtF).appendIso (TC (ZC)) (TLA))
    ((FB).pairRange (.inr (.inr d.1)) (.inr (.inl d.2))) ((FEDagY).adjoint (JT) ≫ JT)
  have c := (copyTransportE_comp Y _ _).symm.trans (congrArg (copyTransportE Y) e)
  have m := (Matrix.submatrix_mul_equiv _ _ (CWE (TC (ZC) ++ TLA)) (CWE (TC (ZC) ++ TLA))
    (CWE (TC (ZC) ++ TLA))).trans (congrArg (fun M => M.submatrix (CWE (TC (ZC) ++ TLA))
      (CWE (TC (ZC) ++ TLA))) c)
  have m' := (Matrix.submatrix_mul_equiv _ _ (RH) (RH) (RH)).trans
    (congrArg (fun M => M.submatrix (RH) (RH)) m)
  exact (congrArg₂ (· * ·) a t).trans m'

set_option maxHeartbeats 8000000 in
/-- **The host comparison of the centre code through the strand of the test at a pair** (Lemma 15.17):
`K (A_Q D) = H (A_Q D)`, from the comparison in the chart of all the shores (`testCentre_K`). -/
theorem testCentre_strand_of_E :
    Y.strandHostK (ZC) ZA (eA) (Y.copyTestPass b) d *
        (Y.strandHostAQ (AXd d) (Y.centreLiftData Hz) (Y.twoLetterWord b) *
          Y.strandHostTD (ZC) (eA) (Y.copyTestCut b) d) =
      Y.strandHostHA (AXd d) (Y.centreLiftData Hz) (Y.twoLetterWord b) *
        (Y.strandHostAQ (AXd d) (Y.centreLiftData Hz) (Y.twoLetterWord b) *
          Y.strandHostTD (ZC) (eA) (Y.copyTestCut b) d) :=
  mul_eq_of_sub_reads (Y.testCentre_k_read Hz b d) (Y.testCentre_ha_read Hz b d) (Y.testCentre_rz_read Hz b d)
    (Y.testCentre_K Hz b d)

end Coords2

end RNatCell

end SymPlGH.Evaluation.Odd.Record
