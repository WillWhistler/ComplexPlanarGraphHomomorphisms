module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCableCentreKD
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


/-- **A comparison on a range read on reindexed coordinates**: if `K` and `H` are reindexings of `K'` and `X`, and `D`
the reindexing of `R` with the middle coordinates an equivalence, then `X R = K' R` gives `K D = H D`. -/
theorem mul_eq_of_sub_reads {a b c a' b' c' : Type} [Fintype b] [Fintype b'] {Kc Hc : Matrix a b ℂ}
    {D : Matrix b c ℂ} {Kt X : Matrix a' b' ℂ} {R : Matrix b' c' ℂ} {e₁ : a → a'} {e₂ : b ≃ b'} {e₃ : c → c'}
    (hk : Kc = Kt.submatrix e₁ e₂) (hh : Hc = X.submatrix e₁ e₂) (hr : D = R.submatrix e₂ e₃)
    (hE : X * R = Kt * R) : Kc * D = Hc * D := by
  subst hk hh hr
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hE]

section Coords

variable (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) (x : Bool) (d : PositionPair S.outer Y.O)

set_option maxHeartbeats 1600000
/-- **The strand form of the host comparison of the centre code from the comparison in the chart of all the
shores** (Lemma 15.17): if, on the range of the vacuum lifts of `d` beside the range of the lift,
the transported pair passage at `d` is the transported adjoint strand passage through the host word carried to `d`,
then `K (A_Q D) = H (A_Q D)`. -/
theorem centre_strand_of_E
    (hE : XPg x d * RZg x d = KTg x d * RZg x d) :
    KXc (ZC) x d * (AQc (AXd d) (Y.centreLiftData Hz) (ZC) x * TDc (ZC) x d) =
      HAc (AXd d) (Y.centreLiftData Hz) (ZC) x * (AQc (AXd d) (Y.centreLiftData Hz) (ZC) x * TDc (ZC) x d) := by
  exact mul_eq_of_sub_reads (Y.centre_k_read Hz x d) (Y.centre_ha_read Hz x d) (Y.centre_rz_read Hz x d) hE
set_option maxHeartbeats 200000

end Coords

end RNatCell

end SymPlGH.Evaluation.Odd.Record
