module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellEndMomentHcut
public import SymPlGH.Evaluation.Odd.Record.CellsJCutLawInputsOf
public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandBlockCountFine
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The Gram of the comparison code on the carrier cut range at the cell (Lemma 15.17)

Lemma 15.17 (the Gram of the product on the cut range counts the grades),
Lemma 15.17.

At the cell, the comparison code on the cut range of the end cut through the passage (`jCutLawInputsOf`) has the
Gram `n = jCutLawInputsOf.n` for its scaled product. Peeling the scale `d_B k²` (`gram_unsmul`) gives the raw Gram
`ρ = n / |d_B k²|²` (`jEndCutRho`), which is the Gram on the carrier cut range of `Y.jFineCut` at `jEndScale` when
the padded unit has a coordinate (`jEndCut_carrierGram`, from `cellJCut_gram_carrier_ofOf`), with `(d_B k_v²)² ρ = n`
for the vacuum of the fine cut (`jEndCut_hn`). With `d_B = hostDB` (`hostDB_eq_fineCut`) this gives the total moment
of the passed centre `hostDB k` from the moment as the trace of the end cut in other coordinates and the unit
normalization `k hostDB s_T s_F = n |Y|` (`cellEndMoment_hcut_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.PJY_2 Notation.EDagY Notation.JCRY Notation.JCMY


/-- The Gram of a scaled map, peeled: `(c v)^* (c v) = n P` gives `v^* v = (n / (c̄ c)) P` for `c ≠ 0`. -/
theorem gram_unsmul {C' : Type*} [Category C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C']
    [MonoidalPreadditive C'] [MonoidalLinear ℂ C'] (dg : MonoidalDagger C') {X Y' : C'} (c n : ℂ) (hc : c ≠ 0)
    (v w : X ⟶ Y') (Pr : Y' ⟶ Y') (hw : w = c • v) (h : dg.adjoint w ≫ w = n • Pr) :
    dg.adjoint v ≫ v = (n / ((starRingEnd ℂ) c * c)) • Pr := by
  subst hw
  have hcc : (starRingEnd ℂ) c * c ≠ 0 := mul_ne_zero ((map_ne_zero _).mpr hc) hc
  rw [LinearMap.map_smulₛₗ, Linear.smul_comp, Linear.comp_smul, smul_smul] at h
  rw [div_eq_inv_mul, ← smul_smul, ← h, smul_smul, inv_mul_cancel₀ hcc, one_smul]

/-- The scale of the product of the comparison code at the cell: `d_B k²` before scaling. -/
abbrev jMulScale : ℂ := (((cellJdB Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer : ℝ) : ℂ)) * cellJk Y.M Y.d ^ 2

/-- **The raw Gram of the comparison code on the cut range at the cell**, from its count `n = jCutLawInputsOf.n`:
`ρ = n / |d_B k²|²`. -/
abbrev jEndCutRho : ℂ := (Y.jCutLawInputsOf.n : ℂ) / ((starRingEnd ℂ) (Y.jMulScale) * Y.jMulScale)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- **The Gram on the carrier cut range of the end cut through the passage is `ρ = n / |d_B k²|²`** with
`n = jCutLawInputsOf.n`, when the padded unit has a coordinate (`cellJCut_gram_carrier_ofOf`). -/
theorem jEndCut_carrierGram
    (hY : Detectors.PaddingPresentations.UnitNonempty (Detectors.PaddingPresentations.tensor
      (Detectors.PaddingPresentations.tensor (PJY true) (PJY false))
      (Detectors.PaddingPresentations.tensor (PJY true) (PJY false)))) :
    PassedCarrier.adj ((Y.jFineCut.cJCutRangeW (Y.jFineCut.cEndCutPass Y.jEndScale) ⊗ₘ
          Y.jFineCut.cJCutRangeW (Y.jFineCut.cEndCutPass Y.jEndScale)) ≫ Y.jFineCut.cPairMulRaw ≫
          Y.jFineCut.cJCutRangeW (Y.jFineCut.cEndCutPass Y.jEndScale)) ≫
      (Y.jFineCut.cJCutRangeW (Y.jFineCut.cEndCutPass Y.jEndScale) ⊗ₘ
          Y.jFineCut.cJCutRangeW (Y.jFineCut.cEndCutPass Y.jEndScale)) ≫ Y.jFineCut.cPairMulRaw ≫
          Y.jFineCut.cJCutRangeW (Y.jFineCut.cEndCutPass Y.jEndScale) =
        Y.jEndCutRho • Y.jFineCut.cJCutRangeW (Y.jFineCut.cEndCutPass Y.jEndScale) := by
  have hg := Y.jCutLawInputsOf.gram.choose_spec.2.2
  have hc0 : Y.jMulScale ≠ 0 :=
    left_ne_zero_of_mul_eq_one (cellJScale_mul Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer)
  have hJM : (JCMY Y.jCutLawInputsOf.Dm) = Y.jMulScale • cJCutMulRawOf Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
      Y.jCutLawInputsOf.Dm := rfl
  have hraw := gram_unsmul (EDagY) Y.jMulScale _ hc0 _ _ _ hJM hg
  have h0 := cellJCut_gram_carrier_ofOf Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
    Y.jCutLawInputsOf.c Y.jCutLawInputsOf.facts.reads Y.jCutLawInputsOf.facts.hv Y.jCutLawInputsOf.facts.hcab
    hraw
  kernel_exact h0 hY

/-- **The scaled Gram of the raw Gram is the count**: `(d_B k_v²)² ρ = n` for the vacuum of `Y.jFineCut`, when the
padded unit has a coordinate. -/
theorem jEndCut_hn
    (hY : Detectors.PaddingPresentations.UnitNonempty (Detectors.PaddingPresentations.tensor
      (Detectors.PaddingPresentations.tensor (PJY true) (PJY false))
      (Detectors.PaddingPresentations.tensor (PJY true) (PJY false)))) :
    ((Y.jFineCut.vacuum.V.dB : ℂ) * (Y.jFineCut.vacuum.k : ℂ) ^ 2) ^ 2 * Y.jEndCutRho = Y.jCutLawInputsOf.n := by
  have hdB := Y.hostDB_eq_fineCut Y.jFineCut hY
  have hk : cellJk Y.M Y.d ^ 2 = (Y.jFineCut.vacuum.k : ℂ) ^ 2 := cellJk_sq_vacuum Y.M Y.d.conjMirror Y.jFineCut
  have hs := scaled_gram_scalar (ρ := 1) (kk := cellJk Y.M Y.d) (kv := Y.jFineCut.vacuum.k) hdB hk
  rw [Complex.ofReal_one, mul_one, mul_one] at hs
  have hne : ((Y.jFineCut.vacuum.V.dB : ℂ) * (Y.jFineCut.vacuum.k : ℂ) ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero (Complex.ofReal_ne_zero.mpr Y.jFineCut.vacuum.V.dB_pos.ne')
      (pow_ne_zero 2 Y.jFineCut.vacuum.k_ne_zero))
  unfold jEndCutRho
  rw [show (starRingEnd ℂ) Y.jMulScale * Y.jMulScale =
      ((Y.jFineCut.vacuum.V.dB : ℂ) * (Y.jFineCut.vacuum.k : ℂ) ^ 2) ^ 2 from hs, mul_div_assoc',
    mul_div_cancel_left₀ _ hne]

/-- **The total moment of the passed centre at the cell is `hostDB k`** (the premise `hcut`), from the
moment as the trace of a matrix `Dm` of the end cut (`hmom`), `Dm` the carrier end cut of `Y.jFineCut`
at `jEndScale` in other coordinates (`hDm`), the padded unit having a coordinate (`hY`) and the unit normalization
`k hostDB s_T s_F = n |Y|` with `n = jCutLawInputsOf.n` (`hk`). -/
theorem cellEndMoment_hcut_of {Z L : Type} [Fintype Z] [Fintype L] (A : Z → Matrix (Fin q) (Fin q) ℂ)
    (Dm : Matrix L L ℂ) (hmom : ∑ z, star (A z).trace * (A z).trace = Dm.trace)
    (e : L ≃ Y.jFineCut.cHost.Y)
    (hDm : ∀ g y, Dm g y = PassedCarrier.mat (Y.jFineCut.cEndCutPass Y.jEndScale) (e g) (e y))
    (hY : Detectors.PaddingPresentations.UnitNonempty (Detectors.PaddingPresentations.tensor
      (Detectors.PaddingPresentations.tensor (PJY true) (PJY false))
      (Detectors.PaddingPresentations.tensor (PJY true) (PJY false)))) {k : ℂ}
    (hk : k * ((Y.hostDB : ℂ) * ((cellVacScale Y.M Y.d true : ℂ) * (cellVacScale Y.M Y.d false : ℂ))) =
      (Y.jCutLawInputsOf.n : ℂ) * Fintype.card Y.jFineCut.cHost.Y) :
    ∑ z, star (A z).trace * (A z).trace = (Y.hostDB : ℂ) * k :=
  Y.cellEndMoment_hcut A Dm hmom e hDm (Y.jEndCut_hn hY) (Y.jEndCut_carrierGram hY)
    (Y.hostDB_eq_fineCut Y.jFineCut hY) hk

end RNatCell

end SymPlGH.Evaluation.Odd.Record
