module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellEndOnWire
public import SymPlGH.Evaluation.Odd.Record.Cell.CellEndCutScale
public import SymPlGH.Evaluation.Odd.Record.Cell.CellEndCupInputs
public import SymPlGH.Evaluation.Odd.Record.Cell.CellEndCutBridge
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentrePointColumn
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJVacReadsCell
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHostChartLMul
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegLamNatural
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentrePasses
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostJIdent
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreLift
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The closed leg at the cell is the compressed end cut (Section 15)

See Section 15.

At `κ = centreKappa`, the closed leg `endOnWire` on the wire twin is the end cut through the passage of the vacuum on
the probe word, conjugated by the realization of the probes (`endOnWire_raw`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 650000
set_option maxRecDepth 8000

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Codes

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EDagY Notation.AWY Notation.BraidedY Notation.ιP Notation.H_pV_etc Notation.UReal
  Notation.inclTF Notation.MP Notation.ScaleS Notation.endW Notation.evW_lamW_etc

/-- The host multiplication on the wire is the probe multiplication scaled by `s`, compressed by
    the inclusions on both inputs and the real probe map on the output. -/
theorem end_mul_wire :
    Y.jHostMulW = ((TW) ⊗ₘ (TW)) ≫ ((ScaleS) • (MP)) ≫ Y.probeRealW := by
  have hadj : (TW).hom.hom = BimCat.adj ((UReal) true).toReal.incl.hom ⊗ₘ
      BimCat.adj ((UReal) false).toReal.incl.hom := BimCat.adj_tensorHom_bim _ _
  apply InducedCategory.hom_ext
  apply InducedCategory.hom_ext
  exact congrArg (fun f => (f ⊗ₘ f) ≫ ((ScaleS) • (MP).hom.hom) ≫ Y.probeRealW.hom.hom) hadj.symm

/-- The passage of the host followed by the adjoint inclusion beside the detector equals the
    adjoint inclusion on the other side followed by the passage `pL`. -/
theorem end_pass_adj :
    (pH) ≫ ((TW) ▷ (BraidedY).hostDetector.obj) = ((BraidedY).hostDetector.obj ◁ (TW)) ≫ (pL) :=
  ((BraidedY).hostDetector_natural fun x => Y.natX_probeIncl x).symm

/-- The passage of the probe word commutes with `eZ`. -/
theorem end_eZ_nat : (pL) ≫ (Y.probeWord ◁ (eZ)) = ((eZ) ▷ Y.probeWord) ≫ (pL) := by
  have h : (pL) ≫ (Y.probeWord ◁ (cwZ)) = ((cwZ) ▷ Y.probeWord) ≫ (pL) :=
    (cellCentre_natural Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm Y.probeWord).symm
  exact (congrArg (fun f => (pL) ≫ (Y.probeWord ◁ f)) (zWordCode_e Y)).trans
    (h.trans (congrArg (fun f => (f ▷ Y.probeWord) ≫ (pL)) (zWordCode_e Y).symm))

/-- The vacuum reading through `eZ` and the inclusion equals the evaluation followed by `lamW`. -/
theorem end_vac_lam : ((tJ) ≫ (eZ)) ≫ (ιP) = (evW) ≫ (lamW) := by
  have h₁ : (tJ) ≫ (ιP) = (evW) := InducedCategory.hom_ext (cellHostIncl_proj Y.M Y.xfer Y.O (corner_one Y.O.res)
      (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm)
  have h₂ : (ιP) ≫ (lamW) = (cwZ) ≫ (ιP) := InducedCategory.hom_ext (cellLambda_incl Y.M Y.xfer Y.O (corner_one
      Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem
          Y.gradeVe_pos)
  have h₃ : (eZ) ≫ (ιP) = (ιP) ≫ (lamW) :=
    (congrArg (· ≫ (ιP)) (zWordCode_e Y)).trans h₂.symm
  exact (Category.assoc _ _ _).trans ((congrArg ((tJ) ≫ ·) h₃).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (lamW)) h₁)))

/-- The cup inputs at the cell. -/
theorem end_cup_inputs (c : FineCut Y.d.conjMirror) : EndCupInputs Y.cellJCupL (evW) (lamW) := by
  have hv := cell_end_cup_inputs Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos c
          Y.cellJVacReads
  exact ⟨InducedCategory.hom_ext hv.1, InducedCategory.hom_ext hv.2⟩

/-- The probe multiplication is associative. -/
theorem end_mu_assoc : ((MP) ▷ Y.probeWord) ≫ (MP) =
    (α_ Y.probeWord Y.probeWord Y.probeWord).hom ≫ (Y.probeWord ◁ (MP)) ≫ (MP) :=
  InducedCategory.hom_ext (cellJHost Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos).mul_assoc

/-- The vacuum passage on the wire is `tJ` beside the probe word, then the passage, then the
    inclusion. -/
theorem end_vacPass : ((tJ) ▷ Y.probeWord) ≫ (pL) ≫ (Y.probeWord ◁ (ιP)) = (vacPassW) := by
  rfl

/-- The end map on the wire is the compressed end cut. -/
theorem endOnWire_raw (c : FineCut Y.d.conjMirror) :
    endOnWire Y (centreKappa Y) = (TW) ≫ (cutW) ≫ Y.probeRealW := by
  have hh := Y.end_cup_inputs c
  exact end_transport (AWY) Y.probeRealW (TW) (MP) Y.jHostMulW (pL) (pH) Y.cellJCupL
    (evW) ((evW) ≫ (lamW)) (ιP) (tJ) (eZ) (centreKappa Y) (ScaleS)
    (cellJk Y.M Y.d ^ 2 * ((Y.hostDB : ℝ) : ℂ)) rfl rfl (zWordCode Y).e_adj
    (probeRealW_comp_adjoint Y) Y.end_mul_wire Y.end_pass_adj
    (cellHostIncl_iso Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm)
    (InducedCategory.hom_ext (cellHostIncl_proj Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm))
    Y.end_vac_lam (zWordCode Y).e_idem Y.end_eZ_nat hh.1 hh.2
    Y.end_mu_assoc
    Y.centreKappa_cut_scale

end RNatCell
end SymPlGH.Evaluation.Odd.Record
