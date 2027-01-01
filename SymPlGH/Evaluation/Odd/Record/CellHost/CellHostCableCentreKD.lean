module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCableCentreKC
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
/-- **The range of the lift word of the centre code beside the lift, after the transported identity of the lift moved
past the word, at a pair, read in the chart of all the shores.** -/
theorem centre_rz_read :
    AQc (AXd d) (Y.centreLiftData Hz) (ZC) x * TDc (ZC) x d = (RZg x d).submatrix (RHc (ZC) x) (RHc (ZC) x) := by
  have a := Y.centre_aq_read Hz x d
  have t := Y.centre_td_read Hz x d
  have e := appendConj_tensor_comp ((ExtF).appendIso (TC (ZC)) (TLX x))
    ((FB).pairRange (.inr (.inr d.1)) (.inr (.inl d.2))) ((FEDagY).adjoint (uX x) ≫ uX x)
  have c := (copyTransportE_comp Y _ _).symm.trans (congrArg (copyTransportE Y) e)
  have m := (Matrix.submatrix_mul_equiv _ _ (CWE (TC (ZC) ++ TLX x)) (CWE (TC (ZC) ++ TLX x))
    (CWE (TC (ZC) ++ TLX x))).trans (congrArg (fun M => M.submatrix (CWE (TC (ZC) ++ TLX x))
      (CWE (TC (ZC) ++ TLX x))) c)
  have m' := (Matrix.submatrix_mul_equiv _ _ (RHc (ZC) x) (RHc (ZC) x) (RHc (ZC) x)).trans
    (congrArg (fun M => M.submatrix (RHc (ZC) x) (RHc (ZC) x)) m)
  exact (congrArg₂ (· * ·) a t).trans m'
set_option maxHeartbeats 200000

end Coords

end RNatCell

end SymPlGH.Evaluation.Odd.Record
