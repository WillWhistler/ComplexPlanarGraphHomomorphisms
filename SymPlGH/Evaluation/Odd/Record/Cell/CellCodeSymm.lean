module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeFamily
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacSymm
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The symmetry of the crossings of the code lifts at the cell (Section 15)

Lemma 15.16 (`c_(Y,X) c_(X,Y) = 1` for the lifts), Lemma 15.17.

The crossing of two lifts depends on the two lifts only. For a total-zero lift `x`, the crossing of `x` through any lift
`y` of the family of the four code lifts is the inverse of the crossing of `y` through `x`, by the comparison on the
squares of the probes (`cellPDDCompareL`, `cellPDDCompareR`, which hold in every family). The opposite order is the
adjoint of the same statement. For two vacuum lifts the crossings are symmetric (`cellLastLiftSymm`), so each is
inverse to the other on both sides, and the inverse agrees with the adjoint, which is a left inverse. So all the
crossings of the code lifts are symmetric (`RNatCell.codeLiftSymm`).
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
  SymPlGH.Evaluation.Odd.Detectors

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.UReal

set_option hygiene false in
local notation "CmpL" => cellPDDCompareL Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer

set_option hygiene false in
local notation "CmpR" => cellPDDCompareR Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer

set_option hygiene false in
local notation "VacSymm" => cellLastLiftSymm Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer

set_option maxHeartbeats 4900000 in
/-- **(Section 15) for the code lifts at the cell**: the crossings of the vacuum lifts and the
total-zero lifts of the two
probes are symmetric, `c_(Y,X) c_(X,Y) = 1`. -/
theorem codeLiftSymm :
    Detectors.Alpha.LiftSymm (D := ExtCY) (S := (ExtCY).side) (side := Sum.elim id id)
      (fun k => ((UReal) k).toReal) Y.codeLifts := by
  have unitary := fun x y => (Y.cellCodeFamily.letters y (.inr (.inr x))).unitary_right
  have pddL := fun y => (Detectors.Alpha.liftCross_eq_power (D := ExtCY) (S := (ExtCY).side)
    (side := Sum.elim id id) (fun k => ((UReal) k).toReal) Y.codeLifts (.inr false) y).trans
    (((CmpL) Y.codeLifts Y.codeLifts_fix Y.codeLifts_anchorLaw y).trans
      (Detectors.Alpha.liftCross_adjoint_power (D := ExtCY) (S := (ExtCY).side) (side := Sum.elim id id)
        (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) Y.codeLifts (fun k => ((UReal) k).unit_retract)
        Y.codeLifts_fix _ Y.codeLifts_anchorLaw (.inr false) y).symm)
  have pddR := fun y => (Detectors.Alpha.liftCross_eq_power (D := ExtCY) (S := (ExtCY).side)
    (side := Sum.elim id id) (fun k => ((UReal) k).toReal) Y.codeLifts (.inr true) y).trans
    (((CmpR) Y.codeLifts Y.codeLifts_fix Y.codeLifts_anchorLaw y).trans
      (Detectors.Alpha.liftCross_adjoint_power (D := ExtCY) (S := (ExtCY).side) (side := Sum.elim id id)
        (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) Y.codeLifts (fun k => ((UReal) k).unit_retract)
        Y.codeLifts_fix _ Y.codeLifts_anchorLaw (.inr true) y).symm)
  refine Detectors.liftSymm_of_agree _ _ (fun x y => ?_) unitary
  rcases x with a | a
  · rcases y with b | b
    · have h2 : Detectors.Alpha.liftCross (D := ExtCY) (S := (ExtCY).side) (side := Sum.elim id id)
            (fun k => ((UReal) k).toReal) Y.codeLifts (.inl b) (.inl a) ≫
          Detectors.Alpha.liftCross (D := ExtCY) (S := (ExtCY).side) (side := Sum.elim id id)
            (fun k => ((UReal) k).toReal) Y.codeLifts (.inl a) (.inl b) = 𝟙 _ :=
        (VacSymm) b a
      have hu := unitary (.inl a) (.inl b)
      exact (Category.id_comp _).symm.trans ((congrArg (· ≫ _) hu.symm).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h2).trans (Category.comp_id _))))
    · cases b
      · rw [pddL (.inl a)]
        exact (Detectors.LiftDagger.adjoint_adjoint' _ _).symm
      · rw [pddR (.inl a)]
        exact (Detectors.LiftDagger.adjoint_adjoint' _ _).symm
  · cases a
    · exact pddL y
    · exact pddR y

end RNatCell

end SymPlGH.Evaluation.Odd.Record
