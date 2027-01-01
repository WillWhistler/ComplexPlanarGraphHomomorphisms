module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellHostStrandRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellHostStrandCable
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyPassage
public import SymPlGH.Paper.Section15CutsTestCutStrandCell
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The host comparison of the grade code through the test of a side, read in the chart of all the shores
(Lemma 15.17)

See Lemma 15.17.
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
  Notation.AXd Notation.FEDagY

variable (Hd : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses) (b : Bool)

set_option hygiene false in
local notation "c" => Y.gradeSortCode Hd

open scoped Notation.UcY Notation.FmY Notation.ULY Notation.BTY Notation.FFamY Notation.CFamY Notation.KX Notation.EF
  Notation.EC Notation.crWord Notation.crLetter Notation.LFX Notation.QFX Notation.LCX Notation.QCX Notation.PFL

section Strand

variable (d : PositionPair S.outer Y.O) (w : Detectors.Alpha.AWords (LObjY)) {A : Detectors.Alpha.AWords (LObjY)}
  {Z : Detectors.Alpha.AWords (FObjY)} (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
  (e' : Z ⟶ Z)

set_option maxHeartbeats 1600000 in
/-- **The transported carried cut moved past a code word is the transport, in the chart of all the shores, of the
identity of the word beside the realized cut**, read on the coordinates of the code beside the strand. -/
theorem strandTd_copy :
    (copyTransportE Y (((FExtY).appendIso ((FAlphY).rword (copyWordAt Y d w)) ((FAlphY).rword Z)).hom ≫
      (𝟙 ((FExtY).wordObj ((FAlphY).rword (copyWordAt Y d w))) ⊗ₘ (FAlphY).realize e'.hom) ≫
      ((FExtY).appendIso ((FAlphY).rword (copyWordAt Y d w)) ((FAlphY).rword Z)).inv)).submatrix
      (((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d w).symm.prodCongr eZ.symm)).trans
        ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y (copyWordAt Y d w) Z).symm))
      (((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d w).symm.prodCongr eZ.symm)).trans
        ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y (copyWordAt Y d w) Z).symm)) =
    (ltensorMat (S.outer.compPass (Fine.wordCar (PcY) (copyBase Y (copyWordAt Y d w))) Y.O.sort Y.O.res.ι)
      (copyTransport Y e')).submatrix
      ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d w).symm.prodCongr eZ.symm))
      ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d w).symm.prodCongr eZ.symm)) := by
  have e4 := copyTransportE_appendIso_tensorHom Y (𝟙 ((FExtY).wordObj ((FAlphY).rword (copyWordAt Y d w))))
    ((FAlphY).realize e'.hom)
  have e5 : copyTransportE Y (𝟙 ((FExtY).wordObj ((FAlphY).rword (copyWordAt Y d w)))) = 1 :=
    copyTransportE_id_of_coiso Y (copy_wordObj_coiso Y _)
  have e6 : copyTransportE Y ((FAlphY).realize e'.hom) = copyTransport Y e' := rfl
  have e7 : Fine.rtensor ((FBWY) ((FExtY).wordObj ((FAlphY).rword Z)))
      (copyTransportE Y (𝟙 ((FExtY).wordObj ((FAlphY).rword (copyWordAt Y d w))))) = 1 :=
    (congrArg (Fine.rtensor ((FBWY) ((FExtY).wordObj ((FAlphY).rword Z)))) e5).trans
      ((Fine.rtensor_eq_rtensorMat _ _).trans Fine.rtensorMat_one)
  have hL := ltensor_eq_ltensorMat Y ((FBWY) ((FExtY).wordObj ((FAlphY).rword (copyWordAt Y d w))))
    (copyTransportE Y ((FAlphY).realize e'.hom))
  have k := congrArg (fun M => M.submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr
      ((copyBaseEquiv Y d w).symm.prodCongr eZ.symm)) ((Equiv.refl (Fin Y.O.k)).prodCongr
      ((copyBaseEquiv Y d w).symm.prodCongr eZ.symm)))
    (e4.trans ((congrArg (fun M => Fine.ltensor Y.O.res (PcY)
      ((FBWY) ((FExtY).wordObj ((FAlphY).rword (copyWordAt Y d w)))) (copyTransportE Y ((FAlphY).realize e'.hom)) * M)
      e7).trans ((Matrix.mul_one _).trans (hL.trans (congrArg (ltensorMat (S.outer.compPass (Fine.wordCar (PcY)
        ((FBWY) ((FExtY).wordObj ((FAlphY).rword (copyWordAt Y d w))))) Y.O.sort Y.O.res.ι)) e6)))))
  have k1 := (Matrix.submatrix_submatrix _ _ _ _ _).symm.trans k
  have hf : (⇑(((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d w).symm.prodCongr eZ.symm)).trans
        ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y (copyWordAt Y d w) Z).symm))) =
      (Prod.map id ((FWAY) ((FAlphY).rword (copyWordAt Y d w)) ((FAlphY).rword Z)).symm) ∘
        ⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d w).symm.prodCongr eZ.symm)) :=
    funext fun _ => rfl
  exact (congrArg₂ (fun rr cc => (copyTransportE Y (((FExtY).appendIso ((FAlphY).rword (copyWordAt Y d w))
    ((FAlphY).rword Z)).hom ≫ (𝟙 ((FExtY).wordObj ((FAlphY).rword (copyWordAt Y d w))) ⊗ₘ
      (FAlphY).realize e'.hom) ≫ ((FExtY).appendIso ((FAlphY).rword (copyWordAt Y d w))
        ((FAlphY).rword Z)).inv)).submatrix rr cc) hf hf).trans k1

end Strand


section Grade

open scoped Notation.PFL Notation.GC

set_option hygiene false in
local notation "TLA" => TL ((AlphY).rword (Y.twoLetterWord b))

set_option hygiene false in
local notation "TxA" => ((RY).evalTree (WireTree.ofList ((AlphY).rword (Y.twoLetterWord b)))).obj

set_option hygiene false in
local notation "XA" => Fine.wordTy (YB) ((CBaseY) (Y.twoLetterWord b))

set_option hygiene false in
local notation "eA" => copyBaseEquiv Y (cellPair₀ Y) (Y.twoLetterWord b)

set_option hygiene false in
local notation "RHA" => (Equiv.prodAssoc _ _ _).symm.trans (Y.strandRRc c (Y.twoLetterWord b))

set_option hygiene false in
local notation "CCA" => Y.strandCCc c (Y.twoLetterWord b)

set_option hygiene false in
local notation "ECut" => (FAlphY).realize (Y.copyTestCut b).hom

/-- `RE`: the transported realized cut of the test beside the grade word, in the chart of all the shores. -/
abbrev testGradeRE :=
  (copyTransportE Y (((ExtF).appendIso (TC c) TLA).hom ≫ (𝟙 ((ExtF).wordObj (TC c)) ⊗ₘ ECut) ≫
    ((ExtF).appendIso (TC c) TLA).inv)).submatrix (CWE (TC c ++ TLA)) (CWE (TC c ++ TLA))

/-- `RP`: the transported range of the total-zero lifts of `d` beside the word of the test. -/
abbrev testGradeRP (d : PositionPair S.outer Y.O) :=
  (copyTransportE Y (((ExtF).appendIso (TC c) TLA).hom ≫
    ((FB).pairRange (.inl (.inr d.1)) (.inl (.inl d.2)) ⊗ₘ 𝟙 ((ExtF).wordObj TLA)) ≫
    ((ExtF).appendIso (TC c) TLA).inv)).submatrix (CWE (TC c ++ TLA)) (CWE (TC c ++ TLA))

/-- `RZ`: the transported range of the total-zero lifts of `d` beside the realized cut of the test. -/
abbrev testGradeRZ (d : PositionPair S.outer Y.O) :=
  (copyTransportE Y (((ExtF).appendIso (TC c) TLA).hom ≫
    ((FB).pairRange (.inl (.inr d.1)) (.inl (.inl d.2)) ⊗ₘ ECut) ≫
    ((ExtF).appendIso (TC c) TLA).inv)).submatrix (CWE (TC c ++ TLA)) (CWE (TC c ++ TLA))

/-- `XP`: the transported passage of the realized word of the total-zero lifts of `d` through the word of the
test. -/
abbrev testGradeXP (d : PositionPair S.outer Y.O) :=
  (copyTransportE Y (((ExtF).appendIso (TC c) TLA).hom ≫
    (FB).pairRealPass (.inl (.inr d.1)) (.inl (.inl d.2)) TLA ≫ ((ExtF).appendIso TLA (TC c)).inv)).submatrix
    (CWE (TLA ++ TC c)) (CWE (TC c ++ TLA))

/-- `KT`: the transported adjoint of the carried strand of the test through the grade word carried to `d`. -/
abbrev testGradeKT (d : PositionPair S.outer Y.O) :=
  (copyTransport Y ((Detectors.Alpha.AWords.dagger (FEDagY) (FObjY)).adjoint
    (Y.copyTestPass b (copyWordAt Y d (c).U)))).submatrix (CWE (TLA ++ TC c)) (CWE (TC c ++ TLA))

set_option maxHeartbeats 8000000 in
/-- **The transported cut of the test moved past the grade word at a pair, read in the chart of all the shores**
(`strandTd_copy`). -/
theorem testGrade_td_read (d : PositionPair S.outer Y.O) :
    Y.strandHostTD c (eA) (Y.copyTestCut b) d = (Y.testGradeRE Hd b).submatrix RHA RHA := by
  have t := Y.strandTd_copy d (c).U (eA) (Y.copyTestCut b)
  have hc := congrArg DFunLike.coe (Y.testGrade_cols_eq Hd b d)
  have t2 := congrArg₂ (fun rr cc => (copyTransportE Y (((FExtY).appendIso ((FAlphY).rword (copyWordAt Y d (c).U))
      ((FAlphY).rword (Y.copyTestWord b))).hom ≫ (𝟙 ((FExtY).wordObj ((FAlphY).rword (copyWordAt Y d (c).U))) ⊗ₘ
        ECut) ≫ ((FExtY).appendIso ((FAlphY).rword (copyWordAt Y d (c).U))
          ((FAlphY).rword (Y.copyTestWord b))).inv)).submatrix rr cc) hc hc
  exact t.symm.trans (t2.trans (Matrix.submatrix_submatrix _ _ _ _ _).symm)


set_option maxHeartbeats 8000000 in
/-- The coordinates of the words in the wire of the grade code and of the test, as a composite of reindexings. -/
theorem testGrade_wire_comp :
    (Prod.map id ((FWAY) (TC c) TLA).symm) ∘
      (⇑((Equiv.refl (Fin Y.O.k)).prodCongr (((Y.copyWireEquiv (TC c)).prodCongr (Y.copyWireEquiv TLA)))) ∘
        ⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) (TC c) TLA))) = ⇑(CWE (TC c ++ TLA)) := by
  cases b <;> rfl

set_option maxHeartbeats 8000000 in
/-- **The transported range of the lift word of the grade code beside the test at a pair, read in the chart of all
the shores** (`stepOne_grade_Q_at`). -/
theorem testGrade_aq_read (d : PositionPair S.outer Y.O) :
    Y.strandHostAQ (AXd d) (Y.gradeLiftData Hd) (Y.twoLetterWord b) = (Y.testGradeRP Hd b d).submatrix RHA RHA := by
  have k1 := kron_conj_submatrix (AXd d) ((CTY) ((Y.gradeLiftData Hd).Q.hom ▷ TxA)) _ _ RHA RHA
    (fun _ => rfl) (fun _ => rfl)
  have k2 := cellTransport_whiskerRight_reix Y (Y.gradeLiftData Hd).Q.hom TxA
    (cellTransport_id_wire Y ((RY).evalTree (WireTree.ofList ((AlphY).rword (Y.twoLetterWord b)))).property)
  have k5 := (congrArg (fun g => kronConj (Y.O.res.α g) ((CTY) (Y.gradeLiftData Hd).Q.hom))
    (Y.cellExch_eq_pairSwap' d)).trans (Y.stepOne_grade_Q_at d true Hd)
  have k3 := congrArg (kronConj (AXd d)) k2
  have k4 := kronConj_reix_owr (AXd d) ((CTY) (Y.gradeLiftData Hd).Q.hom)
    ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c)).obj) ((AlphY).rword TxA))
    ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c)).obj) ((AlphY).rword TxA))
  have lhs := k1.trans (congrArg (fun M => M.submatrix RHA RHA)
    (k3.trans (k4.trans (congrArg (fun M => reix
      ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c)).obj) ((AlphY).rword TxA))
      ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c)).obj) ((AlphY).rword TxA))
      (openWhiskerRight _ M)) k5))))
  have k6 := copyTransportE_appendIso_tensorHom Y ((FB).pairRange (.inl (.inr d.1)) (.inl (.inl d.2)))
    (𝟙 ((FExtY).wordObj TLA))
  have k7 : copyTransportE Y (𝟙 ((FExtY).wordObj TLA)) = 1 :=
    copyTransportE_id_of_coiso Y (copy_wordObj_coiso Y _)
  have k9 := eq_of_one_mul' k6 ((congrArg (Fine.ltensor Y.O.res (PcY) ((FBWY) ((FExtY).wordObj (TC c)))) k7).trans
    (ltensor_one_cell Y _))
  have k10 := rtensor_sub_eq_owr ((FBWY) ((FExtY).wordObj TLA))
    (copyTransportE Y ((FB).pairRange (.inl (.inr d.1)) (.inl (.inl d.2)))) (Y.copyWireEquiv (TC c))
    (Y.copyWireEquiv TLA)
  have hs := Y.testGrade_wire_comp Hd b
  have e1 := sub_fun_eq (copyTransportE Y (((FExtY).appendIso (TC c) TLA).hom ≫
      ((FB).pairRange (.inl (.inr d.1)) (.inl (.inl d.2)) ⊗ₘ 𝟙 ((FExtY).wordObj TLA)) ≫
      ((FExtY).appendIso (TC c) TLA).inv)) hs.symm hs.symm
  have e3 := sub_congr' (sub_congr' k9 (⇑((Equiv.refl (Fin Y.O.k)).prodCongr
    (((Y.copyWireEquiv (TC c)).prodCongr (Y.copyWireEquiv TLA)))))
    (⇑((Equiv.refl (Fin Y.O.k)).prodCongr (((Y.copyWireEquiv (TC c)).prodCongr (Y.copyWireEquiv TLA))))))
    (⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) (TC c) TLA)))
    (⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) (TC c) TLA)))
  have e4 := sub_congr' k10 (⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) (TC c) TLA)))
    (⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) (TC c) TLA)))
  have r := sub_congr' (e1.trans ((Matrix.submatrix_submatrix _ _ _ _ _).symm.trans
    ((Matrix.submatrix_submatrix _ _ _ _ _).symm.trans (e3.trans e4)))).symm RHA RHA
  kernel_exact ktrans% lhs r

set_option maxHeartbeats 8000000 in
/-- **The host passage of the grade code through the test at a pair, read in the chart of all the shores**
(`stepOne_grade_at`). -/
theorem testGrade_ha_read (d : PositionPair S.outer Y.O) :
    Y.strandHostHA (AXd d) (Y.gradeLiftData Hd) (Y.twoLetterWord b) =
      (Y.testGradeXP Hd b d).submatrix CCA RHA := by
  have st := Y.stepOne_grade_at d Hd (Y.gradeLiftData Hd) ((AlphY).rword (Y.twoLetterWord b))
    (Y.gradeLiftQ_both Hd) (Y.gradeLiftU_both_list Hd _)
  have hf := form_eq_submatrix ((CTY) ((Y.gradeLiftData Hd).U (WireTree.ofList ((AlphY).rword (Y.twoLetterWord b)))).hom)
    CCA (Y.strandRRc c (Y.twoLetterWord b)) (Equiv.prodAssoc _ _ _).symm
  have kc := kron_conj_submatrix (AXd d)
    ((CTY) ((Y.gradeLiftData Hd).U (WireTree.ofList ((AlphY).rword (Y.twoLetterWord b)))).hom) _ _ CCA RHA
    (fun _ => rfl) (fun _ => rfl)
  have ex := congrArg (fun g => kronConj (Y.O.res.α g)
    ((CTY) ((Y.gradeLiftData Hd).U (WireTree.ofList ((AlphY).rword (Y.twoLetterWord b)))).hom))
    (Y.cellExch_eq_pairSwap' d)
  have h1 := congrArg (fun M => (ALc (AXd d) (XA × WuC c)) * M * (ARc (AXd d) (WuC c × XA))) hf
  have es := ktrans% ex st
  have h2 := congrArg (fun M => Matrix.submatrix M CCA RHA) es
  kernel_exact ktrans% h1 (ktrans% kc h2)

set_option maxHeartbeats 8000000 in
/-- **The range of the lift word of the grade code beside the test, after the transported cut of the test moved past
the word, at a pair, read in the chart of all the shores.** -/
theorem testGrade_rz_read (d : PositionPair S.outer Y.O) :
    Y.strandHostAQ (AXd d) (Y.gradeLiftData Hd) (Y.twoLetterWord b) * Y.strandHostTD c (eA) (Y.copyTestCut b) d =
      (Y.testGradeRZ Hd b d).submatrix RHA RHA := by
  have a := Y.testGrade_aq_read Hd b d
  have t := Y.testGrade_td_read Hd b d
  have e := appendConj_tensor_comp ((ExtF).appendIso (TC c) TLA)
    ((FB).pairRange (.inl (.inr d.1)) (.inl (.inl d.2))) ECut
  have cc := (copyTransportE_comp Y _ _).symm.trans (congrArg (copyTransportE Y) e)
  have m := (Matrix.submatrix_mul_equiv _ _ (CWE (TC c ++ TLA)) (CWE (TC c ++ TLA))
    (CWE (TC c ++ TLA))).trans (congrArg (fun M => M.submatrix (CWE (TC c ++ TLA)) (CWE (TC c ++ TLA))) cc)
  have m' := (Matrix.submatrix_mul_equiv _ _ RHA RHA RHA).trans (congrArg (fun M => M.submatrix RHA RHA) m)
  kernel_exact ktrans% (congrArg₂ (· * ·) a t) m'

set_option maxHeartbeats 8000000 in
/-- **The host comparison of the grade code through the test of a side from the comparison in the chart of all the
shores** (Lemma 15.17): if, on the range of the total-zero lifts of every pair `d` beside the realized cut of the
test, the transported pair passage at `d` is the transported adjoint of the carried strand of the test through the
grade word carried to `d`, then `K (A_Q D) = H (A_Q D)` at every pair. -/
theorem testGrade_strand_of_E
    (hE : ∀ d : PositionPair S.outer Y.O, Y.testGradeXP Hd b d * Y.testGradeRZ Hd b d =
      Y.testGradeKT Hd b d * Y.testGradeRZ Hd b d) (d : PositionPair S.outer Y.O) :
    Y.strandHostK c (Y.copyTestWord b) (eA) (Y.copyTestPass b) d *
        (Y.strandHostAQ (AXd d) (Y.gradeLiftData Hd) (Y.twoLetterWord b) *
          Y.strandHostTD c (eA) (Y.copyTestCut b) d) =
      Y.strandHostHA (AXd d) (Y.gradeLiftData Hd) (Y.twoLetterWord b) *
        (Y.strandHostAQ (AXd d) (Y.gradeLiftData Hd) (Y.twoLetterWord b) *
          Y.strandHostTD c (eA) (Y.copyTestCut b) d) := by
  have r := Y.testGrade_rz_read Hd b d
  have k := Y.testGrade_k_read Hd b d
  have h := Y.testGrade_ha_read Hd b d
  have m1 := Matrix.submatrix_mul_equiv (Y.testGradeKT Hd b d) (Y.testGradeRZ Hd b d) CCA RHA RHA
  have m2 := Matrix.submatrix_mul_equiv (Y.testGradeXP Hd b d) (Y.testGradeRZ Hd b d) CCA RHA RHA
  have hE' := congrArg (fun M => M.submatrix CCA RHA) (hE d)
  have kr := congrArg₂ (· * ·) k r
  have hr := congrArg₂ (· * ·) h r
  kernel_exact ktrans% (ktrans% (ktrans% kr m1) hE'.symm) (ktrans% m2.symm hr.symm)

end Grade

end RNatCell

end SymPlGH.Evaluation.Odd.Record
