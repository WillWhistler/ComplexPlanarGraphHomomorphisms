module

public import SymPlGH.Evaluation.Odd.Record.PadCutTrace
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCornerBlock
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJEndCutPassAt
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The trace of the end cut at the copied point pair from its padded reading (Lemmas 15.16 and 15.17)

Lemma 15.16, Lemma 15.17 (the pads `S = eW`, `Sᵛ = Wᵛe` of the
matching cut `e`; the end cut through the passage of the vacuum and its
reading by the carrier end cut).

At the cell, with `e` the matching cut, `Co` the pair of probes, `E` the end cut through the passage of the vacuum
read by the padded presentations as the carrier end cut `D`, and `χ = e E e`:

* `cellPosE_Co_commutes`: `e` acts equally on both sides of `Co`;
* `lact_cellPosE_Co_ne_zero`: `e Co ≠ 0`, since `G G^† = e` on the fine host letter and `e` reads as the identity at
  the copied point pair;
* `cellPad_trace_cut_of`, `cellPad_trace_lact_ne_zero`: **the padded map of `χ ⊗ 1_Co` has trace `tr D · tr pad(e Co)`**, with `tr pad(e Co) ≠ 0`;
* `hbr_cut_of_pad`: **the block of `χ` at the copied point pair has the trace of the carrier end cut**, when the
  padded trace of `χ ⊗ 1_Co` is `tr pad(e Co)` times the trace of that block.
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

/-- **The matching cut acts equally on both sides of the pair of probes.** -/
theorem cellPosE_Co_commutes : UnitCommutes (PosEY) (CoY) :=
  Detectors.PaddingPresentations.unitCommutes_tensor
    (cellPosE_Q Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw)
    (cellPosE_P Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw)

/-- The matching cut is idempotent. -/
theorem cellPosE_idemY : (PosEY) ≫ (PosEY) = (PosEY) :=
  SymPlGH.Evaluation.Odd.Record.RNatCell.posE_idem Y

set_option maxHeartbeats 1600000 in
/-- **The matching cut does not kill the fine host letter**: it reads as the identity at the copied point pair. -/
theorem lact_cellPosE_fine_ne_zero : lact (PosEY) (FLY) ≠ 0 := by
  have hpe := cellRead_cellPos_eq Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one])
  have hpa := cell_extHom_cellPosE_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
  have hl := cellRead_lact_diag Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) _ hpa hpe
    (u := Word.letter (Sum.inr (FPY))) (by unfold ExtCoiso; exact BimCat.rangeι_range _ _ _)
  have hact : lact (PosEY) (FLY) ∈ (EActY).actual := by
    rw [← fineCorner_comp_adjoint Y]
    exact (EActY).comp_mem (fineCornerY_actual Y) ((EActY).adjoint_mem (fineCornerY_actual Y))
  intro h0
  have hz : (0 : ℂ) • lact (PosEY) (FLY) = lact (PosEY) (FLY) := by rw [zero_smul, h0]
  have hs := cellRead_smul_of_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) hact
    (c := (0 : ℂ)) (by rw [hz]; exact hact)
  rw [hz, zero_smul, hl] at hs
  obtain ⟨p⟩ : Nonempty (Fine.wordTy (YB) (ReadWords.ProjLetter.base (FPY))) :=
    inferInstanceAs (Nonempty (↥pair.leftSupport × ↥pair.rightSupport))
  have e := congrFun (congrFun hs ((T0Y), p)) ((T0Y), p)
  rw [Matrix.kroneckerMap_apply, Matrix.diagonal_apply_eq, ite_eq_left rfl, one_mul, Matrix.one_apply_eq,
    Matrix.zero_apply] at e
  exact one_ne_zero e

/-- **The matching cut does not kill the pair of probes**: `G G^† = e` on the fine host letter and `e` is natural. -/
theorem lact_cellPosE_Co_ne_zero : lact (PosEY) (CoY) ≠ 0 := by
  intro h0
  apply lact_cellPosE_fine_ne_zero Y
  have hidem : lact (PosEY) (FLY) ≫ lact (PosEY) (FLY) = lact (PosEY) (FLY) :=
    (lact_comp (PosEY) (PosEY) _).trans (congrArg (fun o => lact o _) (cellPosE_idemY Y))
  have hn : lact (PosEY) (FLY) ≫ fineCornerY Y = fineCornerY Y ≫ lact (PosEY) (CoY) :=
    lact_natural (PosEY) (fineCornerY Y)
  have h2 : lact (PosEY) (FLY) ≫ fineCornerY Y = 0 := hn.trans ((congrArg (fineCornerY Y ≫ ·) h0).trans
    Limits.comp_zero)
  have h3 : lact (PosEY) (FLY) ≫ (fineCornerY Y ≫ (EDagY).adjoint (fineCornerY Y)) = 0 :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (EDagY).adjoint (fineCornerY Y)) h2).trans Limits.zero_comp)
  rw [fineCorner_comp_adjoint Y, hidem] at h3
  exact h3

set_option maxHeartbeats 4000000 in
/-- **The padded map of `χ ⊗ 1_Co` has trace `tr Φ · tr pad(e Co)`** (`χ = e E e`) for any reading `Φ` of the end
cut. -/
theorem cellPad_trace_cut_of {ΦD : (QCnY).Xo ⟶ (QCnY).Xo}
    (hR : Detectors.PaddingPresentations.ReadsL₂ (QCnY) (QCnY) (EndCY) ΦD) :
    (Coord.mat (Detectors.PaddingPresentations.padMap (QCnY) ((chiY) ▷ (CoY)))).trace =
      (Coord.mat ΦD).trace *
        (Coord.mat (Detectors.PaddingPresentations.padMap (QCnY) (lact (PosEY) (CoY)))).trace :=
  Detectors.PaddingPresentations.trace_pad_cut_lact (Pr := QCnY) (z := PosEY) (X := CoY) (E := EndCY)
    (cellPosE_idemY Y) (cellPosE_Co_commutes Y) hR

set_option maxHeartbeats 4000000 in
/-- The padded left action of the matching cut on the pair of probes has nonzero trace. -/
theorem cellPad_trace_lact_ne_zero :
    (Coord.mat (Detectors.PaddingPresentations.padMap (QCnY) (lact (PosEY) (CoY)))).trace ≠ 0 :=
  Detectors.PaddingPresentations.trace_pad_lact_ne_zero (QCnY) (cellPosE_idemY Y) (lact_cellPosE_Co_ne_zero Y)

set_option maxHeartbeats 4000000 in
/-- **The block of `χ = e E e` at the copied point pair has the trace of the carrier end cut**
(Lemma 15.17), from the cell form of the padded trace of `χ ⊗ 1_Co`. -/
theorem hbr_cut_of_pad
    (hC : (Coord.mat (Detectors.PaddingPresentations.padMap (QCnY) ((chiY) ▷ (CoY)))).trace =
      (Coord.mat (Detectors.PaddingPresentations.padMap (QCnY) (lact (PosEY) (CoY)))).trace *
        (probeBlk Y (chiY)).trace) :
    (probeBlk Y (lact (PosEY) (CoY) ≫ (EndCY) ≫ lact (PosEY) (CoY))).trace =
      (PassedCarrier.mat (Y.jFineCut.cEndCutPass Y.jEndScale)).trace := by
  obtain ⟨ΦD, hR, hm⟩ := Y.jEndCutPass_reads.read
  have e := hC.symm.trans (cellPad_trace_cut_of Y hR)
  exact (mul_left_cancel₀ (cellPad_trace_lact_ne_zero Y) (e.trans (mul_comm _ _))).trans
    (congrArg Matrix.trace hm)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
