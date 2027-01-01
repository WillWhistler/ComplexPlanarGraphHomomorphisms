module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellEndMomentBlock
public import SymPlGH.Evaluation.Odd.Record.Cell.CellEndCutCorner
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCornerBlock
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The trace of the corner of the end cut from the end cut cut by the position (Lemma 15.17)

Lemma 15.17.

At the copied point pair the reading of the corner map `G` is an isometry `G₀` (`G₀ᴴ G₀ = 1`), and the block of
`G φ G†` is `G₀ᴴ φ₀ G₀`. Since `G† G = lact e` on the probes and the reading is diagonal in the points and takes
composites to products, the block of `lact e` is the projection `P = G₀ G₀ᴴ` (`probeBlk_lact_pos`), and the block of
the cut end cut `lact e ≫ E ≫ lact e` is `P E₀ P` (`probeBlk_cutEnd`). By cyclicity `tr (G₀ᴴ E₀ G₀) = tr (P E₀ P)`
(`trace_conj_isometry_mat`), so the trace of the block of the corner of the end cut is the trace of the block of the cut
end cut (`cornerEnd_trace_eq_cut`). Once that trace is the trace of the carrier end cut, it is the premise `h0` of
`cellsJ_hDW_of_trace` (`cellsJ_cornerTrace_of_cut`, `cellsJ_hDW_of_cut`).
-/

@[expose] public section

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

attribute [local instance] StrandComponent.positionGroup

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.FPY Notation.EDagY Notation.AWY Notation.endW Notation.CRc Notation.T0Y Notation.EndCY Notation.PosEY
  Notation.CoY Notation.GdY

omit [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
/-- **The trace of a conjugate by an isometry** is the trace of the compression by its range projection:
`tr (Cᴴ M C) = tr ((C Cᴴ) M (C Cᴴ))` when `Cᴴ C = 1`. -/
theorem trace_conj_isometry_mat {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (C : Matrix A B ℂ)
    (hC : Cᴴ * C = 1) (M : Matrix A A ℂ) : (Cᴴ * M * C).trace = ((C * Cᴴ) * M * (C * Cᴴ)).trace := by
  have e : (C * Cᴴ) * M * (C * Cᴴ) = C * (Cᴴ * M * C * Cᴴ) := by simp only [Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_comm C (Cᴴ * M * C * Cᴴ), Matrix.mul_assoc (Cᴴ * M * C), hC, Matrix.mul_one]

/-- The block of a composite of actual maps of the probes is the product of the blocks. -/
theorem probeBlk_comp {φ ψ : (CoY) ⟶ (CoY)} (hφ : φ ∈ (EActY).actual) (hψ : ψ ∈ (EActY).actual) :
    probeBlk Y (φ ≫ ψ) = probeBlk Y ψ * probeBlk Y φ := by
  ext a b
  have e := cellRead_comp_pt Y hφ hψ (T0Y) a b
  delta probeBlk
  simp only [Matrix.mul_apply, Matrix.of_apply]
  convert e using 2

/-- **The block of `G† G` is the range projection `G₀ G₀ᴴ` of the reading of the corner map.** -/
theorem probeBlk_adjoint_comp : probeBlk Y ((GdY) ≫ fineCornerY Y) = cornerBlk Y * (cornerBlk Y)ᴴ := by
  have hG := fineCornerY_actual Y
  have hA := cellRead_adjoint Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) hG
  ext a b
  have e := cellRead_comp_pt Y ((EActY).adjoint_mem hG) hG (T0Y) a b
  delta probeBlk cornerBlk
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [e, hA]
  convert rfl using 2
  simp only [Matrix.conjTranspose_apply]

/-- The position of the cell on the probes is actual. -/
theorem lact_posE_actual : lact (PosEY) (CoY) ∈ (EActY).actual :=
  (congrArg (fun f => f ∈ (EActY).actual) (fineCornerY_adjoint_comp Y)).mp
    ((EActY).comp_mem ((EActY).adjoint_mem (fineCornerY_actual Y)) (fineCornerY_actual Y))

/-- **The block of the position of the cell on the probes is `G₀ G₀ᴴ`.** -/
theorem probeBlk_lact_pos : probeBlk Y (lact (PosEY) (CoY)) = cornerBlk Y * (cornerBlk Y)ᴴ :=
  (congrArg (probeBlk Y) (fineCornerY_adjoint_comp Y).symm).trans (probeBlk_adjoint_comp Y)

/-- **The block of the end cut cut by the position on both sides is `P E₀ P`**, `P = G₀ G₀ᴴ`. -/
theorem probeBlk_cutEnd :
    probeBlk Y (lact (PosEY) (CoY) ≫ (EndCY) ≫ lact (PosEY) (CoY)) =
      probeBlk Y (lact (PosEY) (CoY)) * probeBlk Y (EndCY) * probeBlk Y (lact (PosEY) (CoY)) := by
  have hE := cellEndCutPass_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  have hL := lact_posE_actual Y
  have h1 := probeBlk_comp Y hL ((EActY).comp_mem hE hL)
  have h2 := probeBlk_comp Y hE hL
  exact h1.trans (congrArg (fun X => X * probeBlk Y (lact (PosEY) (CoY))) h2)

/-- **The trace of the block of the corner of the end cut is the trace of the block of the cut end cut.** -/
theorem cornerEnd_trace_eq_cut :
    (pointBlock (T0Y) ((CRc) (fineCornerY Y ≫ (EndCY) ≫ (EDagY).adjoint (fineCornerY Y)))).trace =
      (probeBlk Y (lact (PosEY) (CoY) ≫ (EndCY) ≫ lact (PosEY) (CoY))).trace := by
  have hE := cellEndCutPass_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  have h1 := fineCornerY_conj_block Y _ hE
  have h2 := trace_conj_isometry_mat (cornerBlk Y) (cornerBlk_gram Y) (probeBlk Y (EndCY))
  have h4 := (congrArg Matrix.trace (probeBlk_cutEnd Y)).trans
    (congrArg (fun Pm => (Pm * probeBlk Y (EndCY) * Pm).trace) (probeBlk_lact_pos Y))
  have h0 : (pointBlock (T0Y) ((CRc) (fineCornerY Y ≫ (EndCY) ≫ (EDagY).adjoint (fineCornerY Y)))).trace =
      ((cornerBlk Y)ᴴ * probeBlk Y (EndCY) * cornerBlk Y).trace := congrArg Matrix.trace h1
  exact h0.trans (h2.trans h4.symm)

/-- **The premise `h0` from the trace of the cut end cut**: if the block at the copied point pair of
`lact e ≫ E ≫ lact e` has the trace of the carrier end cut, so does the block of the corner of the end cut. -/
theorem cellsJ_cornerTrace_of_cut
    (hcut : (probeBlk Y (lact (PosEY) (CoY) ≫ (EndCY) ≫ lact (PosEY) (CoY))).trace =
      (PassedCarrier.mat (Y.jFineCut.cEndCutPass Y.jEndScale)).trace) :
    (pointBlock (T0Y) ((CRc) (fineCornerY Y ≫ (EndCY) ≫ (EDagY).adjoint (fineCornerY Y)))).trace =
      (PassedCarrier.mat (Y.jFineCut.cEndCutPass Y.jEndScale)).trace :=
  (cornerEnd_trace_eq_cut Y).trans hcut

/-- **The premise `hDW` of the total moment from the trace of the cut end cut.** -/
theorem cellsJ_hDW_of_cut {Lc : Type} [Fintype Lc] (e : Lc ≃ Y.jFineCut.cHost.Y)
    (hcut : (probeBlk Y (lact (PosEY) (CoY) ≫ (EndCY) ≫ lact (PosEY) (CoY))).trace =
      (PassedCarrier.mat (Y.jFineCut.cEndCutPass Y.jEndScale)).trace) :
    ((fineChartRd Y)ᴴ * Y.wireEndMat ((AWY).adjoint Y.probeRealW ≫ (endW) ≫ Y.probeRealW) *
      fineChartRd Y).trace =
        (Matrix.of fun g y => PassedCarrier.mat (Y.jFineCut.cEndCutPass Y.jEndScale) (e g) (e y)).trace :=
  Y.cellsJ_hDW_of_trace e (Y.cellsJ_cornerTrace_of_cut hcut)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
