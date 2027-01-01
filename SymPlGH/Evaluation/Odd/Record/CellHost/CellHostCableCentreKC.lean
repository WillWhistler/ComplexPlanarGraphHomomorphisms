module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCableCentreKB
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The host comparison of the code of the centre: its strand form at a position pair (Lemmas 15.17 and 13.27)

See Lemmas 15.17 and 13.27.

The statements of `CellHostCableGrade` for the code of the centre with its lift data (`centreLiftData`), the vacuum
lifts of the joint family in place of the vacuum lifts:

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
  Notation.KTg_2 Notation.PJXg

section Coords

variable (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) (x : Bool) (d : PositionPair S.outer Y.O)

set_option maxHeartbeats 1600000
/-- **The transported range of the lift word of the centre code beside the lift at a pair, read in the chart of all
the shores** (`stepOne_vac_Q_at`). -/
theorem centre_aq_read :
    AQc (AXd d) (Y.centreLiftData Hz) (ZC) x = (RPg x d).submatrix (RHc (ZC) x) (RHc (ZC) x) := by
  have k1 := kron_conj_submatrix (AXd d) ((CTY) ((Y.centreLiftData Hz).Q.hom ▷ TxW x)) _ _ (RHc (ZC) x) (RHc (ZC) x)
    (fun _ => rfl) (fun _ => rfl)
  have k2 := cellTransport_whiskerRight_reix Y (Y.centreLiftData Hz).Q.hom (TxW x)
    (cellTransport_id_wire Y ((RY).evalTree (TT x)).property)
  have k5 := (congrArg (fun g => kronConj (Y.O.res.α g) ((CTY) (Y.centreLiftData Hz).Q.hom))
    (Y.cellExch_eq_pairSwap' d)).trans (Y.stepOne_vac_Q_at d x Hz)
  have k3 := congrArg (kronConj (AXd d)) k2
  have k4 := kronConj_reix_owr (AXd d) ((CTY) (Y.centreLiftData Hz).Q.hom)
    ((WAY) ((AlphY).rword ((RY).wire (Y.sortList (ZC))).obj) ((AlphY).rword (TxW x)))
    ((WAY) ((AlphY).rword ((RY).wire (Y.sortList (ZC))).obj) ((AlphY).rword (TxW x)))
  have lhs := k1.trans (congrArg (fun M => M.submatrix (RHc (ZC) x) (RHc (ZC) x))
    (k3.trans (k4.trans (congrArg (fun M => reix
      ((WAY) ((AlphY).rword ((RY).wire (Y.sortList (ZC))).obj) ((AlphY).rword (TxW x)))
      ((WAY) ((AlphY).rword ((RY).wire (Y.sortList (ZC))).obj) ((AlphY).rword (TxW x)))
      (openWhiskerRight _ M)) k5))))
  refine lhs.trans ?_
  have k6 := copyTransportE_appendIso_tensorHom Y ((FB).pairRange (.inr (.inr d.1)) (.inr (.inl d.2)))
    (𝟙 ((FExtY).wordObj (TLX x)))
  have k7 : copyTransportE Y (𝟙 ((FExtY).wordObj (TLX x))) = 1 :=
    copyTransportE_id_of_coiso Y (copy_wordObj_coiso Y _)
  have k9 := eq_of_one_mul' k6 ((congrArg (Fine.ltensor Y.O.res (PcY) ((FBWY) ((FExtY).wordObj (TC (ZC))))) k7).trans
    (ltensor_one_cell Y _))
  have k10 := rtensor_sub_eq_owr ((FBWY) ((FExtY).wordObj (TLX x)))
    (copyTransportE Y ((FB).pairRange (.inr (.inr d.1)) (.inr (.inl d.2)))) (Y.copyWireEquiv (TC (ZC)))
    (Y.copyWireEquiv (TLX x))
  have hs := Y.centre_wire_comp Hz x
  have e1 := sub_fun_eq (copyTransportE Y (((FExtY).appendIso (TC (ZC)) (TLX x)).hom ≫
      ((FB).pairRange (.inr (.inr d.1)) (.inr (.inl d.2)) ⊗ₘ 𝟙 ((FExtY).wordObj (TLX x))) ≫
      ((FExtY).appendIso (TC (ZC)) (TLX x)).inv)) hs.symm hs.symm
  have e3 := sub_congr' (sub_congr' k9 (⇑((Equiv.refl (Fin Y.O.k)).prodCongr
    (((Y.copyWireEquiv (TC (ZC))).prodCongr (Y.copyWireEquiv (TLX x))))))
    (⇑((Equiv.refl (Fin Y.O.k)).prodCongr (((Y.copyWireEquiv (TC (ZC))).prodCongr (Y.copyWireEquiv (TLX x)))))))
    (⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) (TC (ZC)) (TLX x))))
    (⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) (TC (ZC)) (TLX x))))
  have e4 := sub_congr' k10 (⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) (TC (ZC)) (TLX x))))
    (⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) (TC (ZC)) (TLX x))))
  exact sub_congr' (e1.trans ((Matrix.submatrix_submatrix _ _ _ _ _).symm.trans
    ((Matrix.submatrix_submatrix _ _ _ _ _).symm.trans (e3.trans e4)))).symm (RHc (ZC) x) (RHc (ZC) x)
set_option maxHeartbeats 200000

end Coords

end RNatCell

end SymPlGH.Evaluation.Odd.Record
