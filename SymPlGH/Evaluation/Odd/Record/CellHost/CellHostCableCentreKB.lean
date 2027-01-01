module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCableCentreKA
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
/-- The coordinates of the words in the wire of the centre code and of the lift, read in the chart of all the shores,
split as the coordinates of the two words. -/
theorem centre_wire_split (z : Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj (TC (ZC) ++ TLX x)))) :
    (FWAY) (TC (ZC)) (TLX x) (Y.copyWireEquiv (TC (ZC) ++ TLX x) z) =
      (Y.copyWireEquiv (TC (ZC)) ((WAY) (TC (ZC)) (TLX x) z).1,
        Y.copyWireEquiv (TLX x) ((WAY) (TC (ZC)) (TLX x) z).2) := by
  cases x <;> rfl
set_option maxHeartbeats 200000

set_option maxHeartbeats 1600000
/-- The coordinates of the words in the wire of the centre code and of the lift, as a composite of reindexings. -/
theorem centre_wire_comp :
    (Prod.map id ((FWAY) (TC (ZC)) (TLX x)).symm) ∘
      (⇑((Equiv.refl (Fin Y.O.k)).prodCongr (((Y.copyWireEquiv (TC (ZC))).prodCongr (Y.copyWireEquiv (TLX x))))) ∘
        ⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) (TC (ZC)) (TLX x)))) = ⇑(CWE (TC (ZC) ++ TLX x)) :=
  funext fun p => Prod.ext rfl ((Equiv.symm_apply_eq _).2 (Y.centre_wire_split Hz x p.2).symm)
set_option maxHeartbeats 200000

set_option maxHeartbeats 1600000
/-- **The transported identity of the lift moved past the host word at a pair, read in the chart of all the
shores** (`tdw_copy`). -/
theorem centre_td_read : TDc (ZC) x d = (REg x).submatrix (RHc (ZC) x) (RHc (ZC) x) := by
  have t := tdw_copy Y x d (ZC).U
  have hc := congrArg DFunLike.coe (Y.centre_cols_eq Hz x d)
  have t2 := congrArg₂ (fun r c' => (copyTransportE Y (((FExtY).appendIso ((FAlphY).rword (copyWordAt Y d (ZC).U))
      ((FAlphY).word (LFX[x]))).hom ≫ (𝟙 ((FExtY).wordObj ((FAlphY).rword (copyWordAt Y d (ZC).U))) ⊗ₘ
        (PJXg x)) ≫ ((FExtY).appendIso ((FAlphY).rword (copyWordAt Y d (ZC).U))
          ((FAlphY).word (LFX[x]))).inv)).submatrix r c') hc hc
  exact t.symm.trans (t2.trans (Matrix.submatrix_submatrix _ _ _ _ _).symm)
set_option maxHeartbeats 200000

end Coords

end RNatCell

end SymPlGH.Evaluation.Odd.Record
