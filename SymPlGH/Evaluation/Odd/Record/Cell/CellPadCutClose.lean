module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadCutTrace
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadTensorTrace
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The trace of the end cut at the copied point pair (Lemmas 15.16 and 15.17)

Lemma 15.16, Lemma 15.17 (the reading at the last pair of slots;
the pads `S = eW`, `Sᵛ = Wᵛe`).

`cellsJ_hbr_cut`: **the block at the copied point pair of `χ = e E e`, `E` the end cut through the passage of the
vacuum, has the trace of the carrier end cut**. The padded trace of `χ ⊗ 1_Co` is `tr pad(e Co)` times the trace of
that block (`cellPad_mat_trace_whiskerRight_cut`), and `tr D · tr pad(e Co)` by the padded reading of `E`
(`hbr_cut_of_pad`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.JCY Notation.CrossEY Notation.MuCY Notation.cSY Notation.FPY Notation.SplRY_SplLY
  Notation.GY_rY_etc Notation.PrJY_PadJY_etc Notation.FMulY Notation.T0Y Notation.F'Y Notation.tauY_cpLY_etc
  Notation.probeInclY_probeRangeY Notation.CoY Notation.GdY Notation.EndCY


set_option maxHeartbeats 4000000 in
/-- **The block at the copied point pair of `χ = e E e` has the trace of the carrier end cut**
(Lemma 15.17): the premise `hcut` of `cellsJ_hDW_of_cut`. -/
theorem cellsJ_hbr_cut :
    (probeBlk Y (lact (PosEY) (CoY) ≫ (EndCY) ≫ lact (PosEY) (CoY))).trace =
      (PassedCarrier.mat (Y.jFineCut.cEndCutPass Y.jEndScale)).trace := by
  have hlr : lact (PosEY) (CoY) = ract (PosEY) (CoY) := cellPosE_Co_commutes Y
  have hea : lact (PosEY) (CoY) ∈ (EActY).actual :=
    Chains.CornerActual.lact_mem (cellPosE_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw) _
  have hEa : (EndCY) ∈ (EActY).actual :=
    cellEndCutPass_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  have hidem : lact (PosEY) (CoY) ≫ lact (PosEY) (CoY) = lact (PosEY) (CoY) :=
    (lact_comp (PosEY) (PosEY) _).trans (congrArg (fun o => lact o _) (cellPosE_idemY Y))
  have hl : (chiY) ≫ lact (PosEY) (CoY) = (chiY) := by
    simp only [Category.assoc, hidem]
  have hr : (chiY) ≫ ract (PosEY) (CoY) = (chiY) := by
    rw [← hlr]; exact hl
  have hC := cellPad_mat_trace_whiskerRight_cut Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) hlr
      ((EActY).comp_mem hea ((EActY).comp_mem hEa hea)) hl hr
  exact hbr_cut_of_pad Y hC

end RNatCell

end SymPlGH.Evaluation.Odd.Record
