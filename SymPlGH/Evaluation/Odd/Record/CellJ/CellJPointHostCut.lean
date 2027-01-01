module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJPointHostLaws
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJPointCut
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The host point of the comparison code on the cut range (Lemma 15.17)

See Lemma 15.17.

For the comparison code `jCutFrob` of the cell on the cut range `J = (D ⊗ D) J′`, with the readings of the vacuum and
the cable of a fine cut:

* `jCutHostPoint_laws`: the host point `jHostPoint` lies in the cut range, is central and idempotent, and the unit is
  the point followed by `jHostShift`;
* `jCutUnit₀_e`, `jCutIncl_unit`, `jCutIncl_wordNat`: the unit `ι ⊗ ι` lies in the cut range, is fixed by the
  projection onto the lift word, and so the inclusion of the lift word is natural for the lift detectors;
* `jCutHostPoint_wordNat`, `jCutHostShift_wordNat`: the pulled host point and the pulled shift are natural.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.CompactOpening SymPlGH.IdempotentCompletion CategoryTheory.Idempotents

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)


open scoped Notation.ExtCY_2 Notation.LObjY Notation.AlphY Notation.EActY Notation.EDagY Notation.RngY Notation.QPY
  Notation.JRgY Notation.RawY Notation.InclY Notation.PLiftY Notation.UReal Notation.HutY_2 Notation.PFixY
  Notation.PLawY Notation.PSymmY Notation.PairW Notation.PLL Notation.HY Notation.DgY
  SymPlGH.Evaluation.Odd.Record.Notation.dBY Notation.etaY Notation.CoY Notation.FamY_3 Notation.JCRY

variable (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)
  (c₀ : Fine.FineCut Y.d.conjMirror)

/-- **The unscaled unit lies in the cut range.** -/
theorem jCutUnit₀_e : (Y.jCutUnit₀ Dm n h).hom ≫ (Y.jCutFrob Dm n h).e = (Y.jCutUnit₀ Dm n h).hom := by
  have e := congrArg (fun f => Y.jScale n • f) (Y.jCutCode Dm n h).unit_supp
  have hs : Y.jScale n * (Y.jScale n)⁻¹ = 1 := Y.jScale_mul_inv h.n_pos
  simp only [Y.jCutCode_unit Dm n h, Linear.smul_comp, smul_smul, hs, one_smul] at e
  exact congrArg InducedCategory.Hom.hom e

include h in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
/-- **The unit `ι ⊗ ι`, read on the lift word and included back, is itself.** -/
theorem jCutIncl_unit :
    ((Y.jCutUnit₀ Dm n h).hom ≫ (EDagY).adjoint (InclY)) ≫ (InclY) = (Y.jCutUnit₀ Dm n h).hom := by
  have a := pull_unit_absorb (Y.jCutFrob Dm n h) (InclY) (cJCutRange_incl_rightOf Y.M Y.xfer Y.O (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos Dm)
    (Y.jCutUnit₀_e Dm n h)
  rw [Category.assoc]
  exact a

include h in
set_option maxHeartbeats 1000000 in
/-- **The inclusion of the two total-zero lifts into the two host letters is natural for every lift detector**
(Lemmas 15.16 and 15.17): it carries the product state of the lift word to that of the host letters. -/
theorem jCutIncl_wordNat :
    type_of% (Detectors.Alpha.DetectorFamily.wordNat_of_state (F := FamY)
      (U := Detectors.Alpha.liftPairWord (PLiftY) true false) (V := jWordLift (Y := Y)) (InclY)
      ((congrArg (· ≫ (InclY)) ((congrArg (· ≫ (EDagY).adjoint (InclY)) (Y.jCutUnit₀_hom Dm n h)).trans
        (Fine.TwistPassage.twistedUnit_liftIncl (cellLastCross_twist Y.M Y.xfer Y.O (corner_one
      Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
        Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos)
        (Y.codeLifts (.inr true)).incl (Y.codeLifts (.inr false)).incl)).symm).trans ((Y.jCutIncl_unit Dm n h).trans
        (Y.jCutUnit₀_hom Dm n h)))
      (Detectors.Alpha.DetectorFamily.realize_actual Y.jHostIncl_actual)) :=
  Detectors.Alpha.DetectorFamily.wordNat_of_state (F := FamY)
    (U := Detectors.Alpha.liftPairWord (PLiftY) true false) (V := jWordLift (Y := Y)) (InclY)
    ((congrArg (· ≫ (InclY)) ((congrArg (· ≫ (EDagY).adjoint (InclY)) (Y.jCutUnit₀_hom Dm n h)).trans
        (Fine.TwistPassage.twistedUnit_liftIncl (cellLastCross_twist Y.M Y.xfer Y.O (corner_one
    Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos)
      (Y.codeLifts (.inr true)).incl (Y.codeLifts (.inr false)).incl)).symm).trans ((Y.jCutIncl_unit Dm n h).trans
        (Y.jCutUnit₀_hom Dm n h)))
    (Detectors.Alpha.DetectorFamily.realize_actual Y.jHostIncl_actual)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- **The host point lies in the cut range, is central and idempotent, and the unit is the point followed by the
shift** (Lemma 15.17). -/
theorem jCutHostPoint_laws
    (hv : CellJVacReads Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer)
    (hc : CellJCable Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer c₀) :
    Y.jHostPoint c₀ n ≫ (Y.jCutFrob Dm n h).e = Y.jHostPoint c₀ n ∧
      Structure.RangeFrobenius.carrierL (Y.jCutFrob Dm n h).mul (Y.jHostPoint c₀ n) =
        Structure.RangeFrobenius.carrierR (Y.jCutFrob Dm n h).mul (Y.jHostPoint c₀ n) ∧
      Y.jHostPoint c₀ n ≫ Structure.RangeFrobenius.carrierL (Y.jCutFrob Dm n h).mul (Y.jHostPoint c₀ n) =
        Y.jHostPoint c₀ n ∧
      (Y.jCutFrob Dm n h).unit = Y.jHostPoint c₀ n ≫ Y.jHostShift c₀ n := by
  obtain ⟨T, hT, hTc⟩ := hc
  have hP := cellJDiag_cutRange Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer
    Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos c₀ hv Dm h.2.2.2
  have hBJ := cJCutRange_range Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer
    Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos c₀ hv Dm
  have hJB := cJRange_cutRange Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer
    Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos c₀ hv Dm h.2.1.adj
  have hBm : (Y.jCutFrob Dm n h).mul = Y.jScale n • (((JCRY Dm) ⊗ₘ (JCRY Dm)) ≫ (RawY) ≫ (JCRY Dm)) :=
    smul_smul _ _ _
  have hBu : (Y.jCutFrob Dm n h).unit = Y.jUnitScale n • ((λ_ (𝟙_ _)).inv ≫ ((etaY) ⊗ₘ (etaY))) := smul_smul _ _ _
  have a := cellJDiag_pointLaws Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer
    Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos c₀ hv hT hTc (Y.jCutFrob Dm n h) (Y.jScale_ne h.n_pos) hBJ hJB hP hBm
    hBu
  exact a

include h in
set_option maxHeartbeats 1000000 in
/-- **The pull-back of the host point to the lift word is natural for the lift detectors.** -/
theorem jCutHostPoint_wordNat
    (hv : CellJVacReads Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer) :
    type_of% (Detectors.Alpha.DetectorFamily.WordNat.pull_point
      (Detectors.Alpha.DetectorFamily.WordNat.smul (cellJDiag_wordNat Y.M Y.xfer Y.O (corner_one Y.O.res)
      (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR
        Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos c₀ hv)
        (Y.jHostR c₀ / Y.jScale n)) (Y.jCutIncl_wordNat Dm n h)) :=
  Detectors.Alpha.DetectorFamily.WordNat.pull_point
    (Detectors.Alpha.DetectorFamily.WordNat.smul (cellJDiag_wordNat Y.M Y.xfer Y.O (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR
      Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos c₀ hv)
      (Y.jHostR c₀ / Y.jScale n)) (Y.jCutIncl_wordNat Dm n h)

include h in
set_option maxHeartbeats 1000000 in
/-- **The shift conjugated by the inclusion of the lift word is natural for the lift detectors.** -/
theorem jCutHostShift_wordNat :
    type_of% (Detectors.Alpha.DetectorFamily.WordNat.conj
      (Detectors.Alpha.DetectorFamily.WordNat.smul (cellJUnitCut_wordNat Y.M Y.xfer Y.O (corner_one Y.O.res)
      (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec
        Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer) (Y.jUnitScale n * Y.jScale n / Y.jHostR c₀))
      (Y.jCutIncl_wordNat Dm n h)) :=
  Detectors.Alpha.DetectorFamily.WordNat.conj
    (Detectors.Alpha.DetectorFamily.WordNat.smul (cellJUnitCut_wordNat Y.M Y.xfer Y.O (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec
      Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer) (Y.jUnitScale n * Y.jScale n / Y.jHostR c₀))
    (Y.jCutIncl_wordNat Dm n h)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
