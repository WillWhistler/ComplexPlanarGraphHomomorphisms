module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutSelfPass
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJPointHostCut
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The comparison code on the cut range on the lift word, and its algebra of detector ranges (Lemma 15.17)

Lemma 15.17 (`J` is a range in `X_t ⊗ X_f`; the product and the unit before scaling),
Lemma 15.17 (the structure maps of a code are central for the detector ranges).

* `jLiftCutPull`: the code on the cut range pulled back along the inclusion `j` of the lift word;
* `jLiftCutLaws`: **its laws on the lift word**: the product and the unit are multiples of the product and of the
  unit `ι ⊗ ι` before scaling read on the lift word, the unit is the tensor of the states of the two lifts, in the
  range and a unit of the product, all actual;
* `jBtcCut`, `jBtcCut_central`: **the code as an algebra of the self-adjoint ranges of the natural component of the
  lift detectors**, with central structure maps when the end cut is natural for the wires.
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
  Notation.PLawY Notation.PSymmY Notation.PairW Notation.PLL Notation.CoY Notation.JCRY Notation.etaY Notation.InclActY

variable (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)

set_option maxRecDepth 8000 in
/-- The projection of the cut Frobenius algebra absorbs the range of the inclusion. -/
theorem jCutFrob_pdd : (Y.jCutFrob Dm n h).e ≫ (EDagY).adjoint (InclY) ≫ (InclY) = (Y.jCutFrob Dm n h).e :=
  Y.jCutRange_pdd Dm

set_option maxRecDepth 8000 in
/-- The range of the inclusion absorbs the projection of the cut Frobenius algebra. -/
theorem jCutFrob_pdd' : (EDagY).adjoint (InclY) ≫ (InclY) ≫ (Y.jCutFrob Dm n h).e = (Y.jCutFrob Dm n h).e :=
  Y.jCutRange_pdd' Dm

/-- **The code on the cut range pulled back to the lift word.** -/
abbrev jLiftCutPull : RangeFrobenius (EDagY) (PairW) :=
  (Y.jCutFrob Dm n h).pull (InclY) (Y.jCutFrob_pdd Dm n h) (Y.jCutFrob_pdd' Dm n h)

/-- The multiplication of the cut Frobenius algebra is the unscaled multiplication times `jScale
    n`. -/
theorem jCutFrob_mul_eq : (Y.jCutFrob Dm n h).mul = Y.jScale n • (Y.jCutMul₀ Dm n h).hom :=
  congrArg InducedCategory.Hom.hom (Y.jCutCode_mul Dm n h)

/-- The unit of the cut Frobenius algebra is the unscaled unit times the inverse of `jScale n`. -/
theorem jCutFrob_unit_eq : (Y.jCutFrob Dm n h).unit = (Y.jScale n)⁻¹ • (Y.jCutUnit₀ Dm n h).hom :=
  congrArg InducedCategory.Hom.hom (Y.jCutCode_unit Dm n h)

set_option linter.unusedSimpArgs false in
/-- The base unit is a left unit for the base multiplication, up to the projection. -/
theorem jCutUnit_mul₀' : (λ_ _).inv ≫ (Y.jCutUnit₀ Dm n h ▷ Y.jWord) ≫ Y.jCutMul₀ Dm n h = (Y.jCutCode Dm n h).e := by
  have e := (Y.jCutCode Dm n h).unit_mul
  have hs : (Y.jScale n)⁻¹ * Y.jScale n = 1 := inv_mul_cancel₀ (Y.jScale_ne h.n_pos)
  have hs' : Y.jScale n * (Y.jScale n)⁻¹ = 1 := Y.jScale_mul_inv h.n_pos
  simp only [Y.jCutCode_unit Dm n h, Y.jCutCode_mul Dm n h, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    Linear.comp_smul, smul_smul, hs, hs', one_smul] at e
  exact e

/-- The base unit absorbs the projection. -/
theorem jCutUnit₀_e' : Y.jCutUnit₀ Dm n h ≫ (Y.jCutCode Dm n h).e = Y.jCutUnit₀ Dm n h := by
  have e := congrArg (fun f => Y.jScale n • f) (Y.jCutCode Dm n h).unit_supp
  have hs : Y.jScale n * (Y.jScale n)⁻¹ = 1 := Y.jScale_mul_inv h.n_pos
  simp only [Y.jCutCode_unit Dm n h, Linear.smul_comp, smul_smul, hs, one_smul] at e
  exact e

/-- The unscaled unit is a unit of the unscaled product, on two copies. -/
theorem jCutUnit₀_mul₀ : (λ_ (𝟙_ _)).inv ≫ ((Y.jCutUnit₀ Dm n h).hom ⊗ₘ (Y.jCutUnit₀ Dm n h).hom) ≫
    (Y.jCutMul₀ Dm n h).hom = (Y.jCutUnit₀ Dm n h).hom :=
  congrArg InducedCategory.Hom.hom (unit_tensor_mul_of (Y.jCutUnit_mul₀' Dm n h) (Y.jCutUnit₀_e' Dm n h))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
/-- The multiplication of the pulled-back cut algebra on the lift is `jScale n` times the unscaled
    cut multiplication conjugated by the inclusion. -/
theorem jLiftCut_mul_eq : (Y.jLiftCutPull Dm n h).mul =
    Y.jScale n • (((InclY) ⊗ₘ (InclY)) ≫ (Y.jCutMul₀ Dm n h).hom ≫ (EDagY).adjoint (InclY)) := by
  have a := pull_mul_smul (Y.jCutFrob Dm n h) (InclY) (Y.jCutFrob_pdd Dm n h) (Y.jCutFrob_pdd' Dm n h)
    (Y.jCutFrob_mul_eq Dm n h)
  exact a

set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
/-- The unit of the pulled-back cut algebra on the lift is the inverse of `jScale n` times the
    unscaled cut unit followed by the adjoint inclusion. -/
theorem jLiftCut_unit_eq : (Y.jLiftCutPull Dm n h).unit =
    (Y.jScale n)⁻¹ • ((Y.jCutUnit₀ Dm n h).hom ≫ (EDagY).adjoint (InclY)) := by
  have a := pull_unit_smul (Y.jCutFrob Dm n h) (InclY) (Y.jCutFrob_pdd Dm n h) (Y.jCutFrob_pdd' Dm n h)
    (Y.jCutFrob_unit_eq Dm n h)
  exact a

set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
/-- The pulled-back unit absorbs the projection. -/
theorem jLiftCut_unit_e : ((Y.jCutUnit₀ Dm n h).hom ≫ (EDagY).adjoint (InclY)) ≫ (Y.jLiftCutPull Dm n h).e =
    (Y.jCutUnit₀ Dm n h).hom ≫ (EDagY).adjoint (InclY) := by
  have a := pull_point_e (Y.jCutFrob Dm n h) (InclY) (Y.jCutFrob_pdd Dm n h) (Y.jCutFrob_pdd' Dm n h)
    (Y.jCutUnit₀_e Dm n h)
  exact a

set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
/-- The pulled-back unit is a unit for the pulled-back multiplication. -/
theorem jLiftCut_unit_mul : (λ_ (𝟙_ _)).inv ≫ (((Y.jCutUnit₀ Dm n h).hom ≫ (EDagY).adjoint (InclY)) ⊗ₘ
      ((Y.jCutUnit₀ Dm n h).hom ≫ (EDagY).adjoint (InclY))) ≫
      ((InclY) ⊗ₘ (InclY)) ≫ (Y.jCutMul₀ Dm n h).hom ≫ (EDagY).adjoint (InclY) =
    (Y.jCutUnit₀ Dm n h).hom ≫ (EDagY).adjoint (InclY) := by
  have a := pull_point_mul (Y.jCutFrob Dm n h) (InclY) (Y.jCutFrob_pdd Dm n h) (Y.jCutUnit₀_e Dm n h)
    (Y.jCutUnit₀_mul₀ Dm n h)
  exact a

set_option maxRecDepth 8000 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
/-- The unscaled unit read on the lift word is the tensor of the states of the two lifts. -/
theorem jCutUnit₀_incl :
    (Y.jCutUnit₀ Dm n h).hom ≫ (EDagY).adjoint (InclY) =
      (λ_ (𝟙_ _)).inv ≫ ((((λ_ (𝟙_ _)).inv ≫ ((ExtCY).Q.unit ⊗ₘ ((λ_ (𝟙_ _)).inv ≫ ((ExtCY).Q.unit ⊗ₘ 𝟙 (𝟙_ _))))) ≫
        (EDagY).adjoint (Y.codeLifts (.inr true)).incl) ⊗ₘ
        (((λ_ (𝟙_ _)).inv ≫ ((ExtCY).P.unit ⊗ₘ ((λ_ (𝟙_ _)).inv ≫ ((ExtCY).P.unit ⊗ₘ 𝟙 (𝟙_ _))))) ≫
          (EDagY).adjoint (Y.codeLifts (.inr false)).incl)) := by
  have e := Fine.TwistPassage.twistedUnit_liftIncl (cellLastCross_twist Y.M Y.xfer Y.O (corner_one Y.O.res)
      (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR
    Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos) (Y.codeLifts (.inr true)).incl
    (Y.codeLifts (.inr false)).incl
  have hu := Y.jCutUnit₀_hom Dm n h
  exact (congrArg (· ≫ (EDagY).adjoint (InclY)) hu).trans e

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
/-- **The laws of the code on the cut range on the lift word** (Lemma 15.17). -/
def jLiftCutLaws : Detectors.Alpha.LiftPairLaws (PLiftY) (Y.jLiftCutPull Dm n h) where
  m₀ := ((InclY) ⊗ₘ (InclY)) ≫ (Y.jCutMul₀ Dm n h).hom ≫ (EDagY).adjoint (InclY)
  u₀ := (Y.jCutUnit₀ Dm n h).hom ≫ (EDagY).adjoint (InclY)
  a := Y.jScale n
  b := (Y.jScale n)⁻¹
  hmul := Y.jLiftCut_mul_eq Dm n h
  hunit := Y.jLiftCut_unit_eq Dm n h
  hstate := Y.jCutUnit₀_incl Dm n h
  he := Y.jLiftCut_unit_e Dm n h
  hm := Y.jLiftCut_unit_mul Dm n h
  ea := (EActY).comp_mem (InclActY) ((EActY).comp_mem h.2.2.1 ((EActY).adjoint_mem (InclActY)))
  ma := (EActY).comp_mem (Detectors.Alpha.actual_tensorHom _ Y.jHostIncl_actual Y.jHostIncl_actual)
    ((EActY).comp_mem (Y.jCutMul₀_actual Dm n h) ((EActY).adjoint_mem Y.jHostIncl_actual))
  ua := (EActY).comp_mem (Y.jCutUnit₀_actual Dm n h) ((EActY).adjoint_mem Y.jHostIncl_actual)

/-- **The code on the cut range as an algebra of the self-adjoint ranges of the natural component of the lift
detectors** (Lemma 15.17 and Section 44). -/
abbrev jBtcCut :=
  Detectors.Alpha.liftPairRange (D := ExtCY) (S := (ExtCY).side) (side := id)
    (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (fun k => ((UReal) k).unit_retract)
    (PFixY) (HutY) (PLawY) (PSymmY) (Y.jLiftCutLaws Dm n h)

variable (hE : Y.JCutWireNat Dm)

include hE in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
/-- The projection of the pulled-back cut algebra is natural for the wire passages. -/
theorem jLiftCut_wire_e (b : Bool) : ObjNatural (PLL b) (PLL b) (Y.jLiftCutPull Dm n h).e :=
  (Y.jIncl_wire b).comp ((show ObjNatural (Y.jLetterPass b) (Y.jLetterPass b) (Y.jCutFrob Dm n h).e from
    Y.jCutLetterPass_natE Dm n h hE b).comp (Y.jIncl_wire b).adjoint)

include hE in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
/-- The multiplication of the pulled-back cut algebra is natural for the wire passages. -/
theorem jLiftCut_wire_mul (b : Bool) :
    ObjNatural ((PLL b).tensorLeft (PLL b)) (PLL b) (Y.jLiftCutPull Dm n h).mul := by
  have hm : ObjNatural ((Y.jLetterPass b).tensorLeft (Y.jLetterPass b)) (Y.jLetterPass b) (Y.jCutFrob Dm n h).mul := by
    rw [Y.jCutFrob_mul_eq Dm n h]
    exact objNatural_smul _ (Y.jCutLetterPass_natMul Dm n h hE b)
  exact (ObjNatural.tensor (Y.jIncl_wire b) (Y.jIncl_wire b)).comp (hm.comp (Y.jIncl_wire b).adjoint)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
/-- The unit of the pulled-back cut algebra is natural for the wire passages. -/
theorem jLiftCut_wire_unit (b : Bool) :
    ObjNatural (Passage.ofUnit ((ExtCY).letter b)) (PLL b) (Y.jLiftCutPull Dm n h).unit := by
  have hu : ObjNatural (Passage.ofUnit ((ExtCY).letter b)) (Y.jLetterPass b) (Y.jCutFrob Dm n h).unit := by
    rw [Y.jCutFrob_unit_eq Dm n h]
    exact objNatural_smul _ (Y.jCutLetterPass_unitFlip Dm n h b)
  exact hu.comp (Y.jIncl_wire b).adjoint

include hE in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
/-- **The structure maps of the code on the cut range are central for the detector ranges** (Lemma 15.17). -/
theorem jBtcCut_central :
    IsCentral Y.jLiftRanges.tcRangeCentralLetters (U := .tensor (.letter true) (.letter false))
        (W := .tensor (.letter true) (.letter false)) (Y.jBtcCut Dm n h).e ∧
      IsCentral Y.jLiftRanges.tcRangeCentralLetters
        (U := .tensor (.tensor (.letter true) (.letter false)) (.tensor (.letter true) (.letter false)))
        (W := .tensor (.letter true) (.letter false)) (Y.jBtcCut Dm n h).mul ∧
      IsCentral Y.jLiftRanges.tcRangeCentralLetters (U := .empty) (W := .tensor (.letter true) (.letter false))
        (Y.jBtcCut Dm n h).unit := by
  have a := Detectors.Alpha.liftPairRange_central_of_wires (D := ExtCY) (S := (ExtCY).side) (side := id)
    (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (PLiftY) (fun k => ((UReal) k).unit_retract)
    (PFixY) (HutY) (PLawY) (PSymmY) (Y.jLiftCutPull Dm n h) (Y.jLiftCutLaws Dm n h) (Y.jLiftCut_wire_e Dm n h hE)
    (Y.jLiftCut_wire_mul Dm n h hE) (Y.jLiftCut_wire_unit Dm n h)
  exact a

end RNatCell

end SymPlGH.Evaluation.Odd.Record
