module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellHostStrandCentreLift
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyStepOneGradeE
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The crossings of the vacuum lifts of all the shores through the strand of the test of a side (Lemma 15.16)

Lemma 15.16 (`c_(Y,X) c_(X,Y) = 1`), at the cell of a support pair, for the total-zero lift `P_DD` of the shore of a
side read in the carried square of the probe (`copyTestIncl`):

* `testCentre_cross_symm`: the crossing of a vacuum lift of all the shores through the strand of the test is a left
  inverse of the passage of the test through the lift (the symmetry of the joint family of lifts);
* `testCentre_cross_rule`: the range of the strand of the test in the realization word of the square of the probe
  passes the cabled passages of every vacuum lift (the projection rule of the vacuum lifts);
* `testCentre_pair_realize`: **the realized adjoint of the carried strand of the test through the word of two vacuum
  lifts is the passage of the realized word through the realization word of the square of the probe, on the range of
  the realized word beside the range of the test**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.OrderedCoordinateMatrix
  SymPlGH.Evaluation.Odd.Detectors.LiftDagger

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.EDagY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.RngY

without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.RY

without_info_trees
open scoped Notation.EWY

without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.PcY

without_info_trees
open scoped Notation.passcY

without_info_trees
open scoped Notation.BBY

without_info_trees
open scoped Notation.UC

without_info_trees
open scoped Notation.WC

without_info_trees
open scoped Notation.FmY

without_info_trees
open scoped Notation.c0Y

without_info_trees
open scoped Notation.ExtF

without_info_trees
open scoped Notation.hLY

without_info_trees
open scoped Notation.hWY

without_info_trees
open scoped Notation.TC

without_info_trees
open scoped Notation.uLY

without_info_trees
open scoped Notation.WTF

without_info_trees
open scoped Notation.ActF

without_info_trees
open scoped Notation.SidesF

without_info_trees
open scoped Notation.FRealF

without_info_trees
open scoped Notation.LiftF

without_info_trees
open scoped Notation.VacF

without_info_trees
open scoped Notation.BothF

without_info_trees
open scoped Notation.FB

without_info_trees
open scoped Notation.GC

without_info_trees
open scoped Notation.ZC

without_info_trees
open scoped Notation.WL

without_info_trees
open scoped Notation.TL

without_info_trees
open scoped Notation.CBaseY

without_info_trees
open scoped Notation.CTY

without_info_trees
open scoped Notation.FExtY

without_info_trees
open scoped Notation.FSidesY

without_info_trees
open scoped Notation.FUnitY

without_info_trees
open scoped Notation.FVacY

without_info_trees
open scoped Notation.FRngY

without_info_trees
open scoped Notation.FAlphY

without_info_trees
open scoped Notation.FObjY

without_info_trees
open scoped Notation.FFixY

without_info_trees
open scoped Notation.FHutY

without_info_trees
open scoped Notation.FLawY

without_info_trees
open scoped Notation.FVF

without_info_trees
open scoped Notation.TX

without_info_trees
open scoped Notation.uX

without_info_trees
open scoped Notation.symmB_2

without_info_trees
open scoped Notation.FixB

without_info_trees
open scoped Notation.HutB

without_info_trees
open scoped Notation.LawB

without_info_trees
open scoped Notation.FEWY

without_info_trees
open scoped Notation.FBWY

without_info_trees
open scoped Notation.jFY_FDagY_etc


set_option hygiene false in
local notation "CXY" => conjCross (D := FExtY) (S := FSidesY) (side := id) (fun k => ((FUnitY) k).toReal)
  (fun k => ((FUnitY) k).retract) (FVacY) (fun k => ((FUnitY) k).unit_retract) (FFixY)

set_option hygiene false in
local notation "JT" b:max => (Y.copyTestIncl b ≫ (FAlphY).rincl (Y.copyTestWord b))

set_option maxHeartbeats 1600000 in
/-- **The crossing of a vacuum lift of all the shores through the strand of the test is a left inverse of the
passage of the test through the lift** (Lemma 15.16, `c_(Y,X) c_(X,Y) = 1`): the symmetry of the joint family of
the lifts of the codes and the vacuum lifts, at the vacuum lift and the total-zero lift of the shore of the side. -/
theorem testCentre_cross_symm (b : Bool) (k : Fin (FmY).hR ⊕ Fin (FmY).hL) :
    (CXY) (Y.copyTestLift b) (Y.copyTestIncl b) k ≫ (Y.copyTestLetters b (.inr (.inr k))).map = 𝟙 _ := by
  kernel_exact (symmB) (.inr k) (.inl (cellLiftSide Y.M Y.O (cellPair₀ Y) b))

/-- The inclusion of the range of the test into the realization word of the carried square of the probe is an
isometry. -/
theorem testCentre_J_iso (b : Bool) : (JT b) ≫ (FEDagY).adjoint (JT b) = 𝟙 _ := by
  have hw := (FAlphY).rincl_iso (Y.copyTestWord b)
  have h2 : (FAlphY).rincl (Y.copyTestWord b) ≫ (FEDagY).adjoint ((FAlphY).rincl (Y.copyTestWord b)) ≫
      (FEDagY).adjoint (Y.copyTestIncl b) = (FEDagY).adjoint (Y.copyTestIncl b) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (FEDagY).adjoint (Y.copyTestIncl b)) hw).trans
      (Category.id_comp _))
  rw [(FEDagY).adjoint_comp, Category.assoc]
  exact (congrArg (Y.copyTestIncl b ≫ ·) h2).trans (Y.copyTestIncl_iso b)

set_option maxHeartbeats 1600000 in
/-- **The range of the strand of the test in the realization word of the carried square of the probe passes the
cabled passages of every vacuum lift of all the shores** (Lemma 15.16): the projection rule of the vacuum lifts at the
actual idempotent `J^* J`. -/
theorem testCentre_cross_rule (b : Bool) (k : Fin (FmY).hR ⊕ Fin (FmY).hL) :
    (((FVacY) k).range ◁ ((FEDagY).adjoint (JT b) ≫ (JT b))) ≫
        ((FExtY).cablePassage ((FVacY) k).letterPassage ((FAlphY).rword (Y.copyTestWord b))).map =
      ((FExtY).cablePassage ((FVacY) k).letterPassage ((FAlphY).rword (Y.copyTestWord b))).map ≫
        (((FEDagY).adjoint (JT b) ≫ (JT b)) ▷ ((FVacY) k).range) := by
  have hJ : (JT b) ∈ (FActY).actual :=
    (FActY).comp_mem (Y.copyTestLift b).incl_actual ((FAlphY).rincl_actual (Y.copyTestWord b))
  have hA : (FEDagY).adjoint (JT b) ≫ (JT b) ∈ (FActY).actual := (FActY).comp_mem ((FActY).adjoint_mem hJ) hJ
  have hi : ((1 : ℂ) • ((FEDagY).adjoint (JT b) ≫ (JT b))) ≫ ((1 : ℂ) • ((FEDagY).adjoint (JT b) ≫ (JT b))) =
      (1 : ℂ) • ((FEDagY).adjoint (JT b) ≫ (JT b)) := by
    rw [one_smul]
    exact range_idem (Y.testCentre_J_iso b)
  have h := famVacLift_projRule Y.M Y.xfer Y.d Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv (cellPair₀ Y) Y.lxfer k hA 1 hi
  unfold WordNatural at h
  rw [one_smul] at h
  kernel_exact h

set_option maxHeartbeats 1600000 in
/-- **The realized adjoint of the carried strand of the test through the word of two vacuum lifts** (Lemma 15.16): it
is the passage of the realized word of the two lifts through the realization word of the carried square of the probe,
after the range of the realized word beside the range `J^* J` of the test. -/
theorem testCentre_pair_realize (b : Bool) (ka kb : Fin (FmY).hR ⊕ Fin (FmY).hL) :
    (FAlphY).realize (U := FreeMonoidalCategory.tensor ((FVF).pairW ka kb) (Y.copyTestWord b))
        (V := FreeMonoidalCategory.tensor (Y.copyTestWord b) ((FVF).pairW ka kb))
        ((FEDagY).adjoint (Y.copyTestPass b ((FVF).pairW ka kb)).hom) =
      ((FExtY).appendIso _ _).hom ≫
        ((FVF).pairRange ka kb ⊗ₘ ((FEDagY).adjoint (JT b) ≫ (JT b))) ≫
        (FVF).pairRealPass ka kb ((FAlphY).rword (Y.copyTestWord b)) ≫ ((FExtY).appendIso _ _).inv := by
  have H := conjPass_pair_realize (D := FExtY) (S := FSidesY) (side := id) (fun k => ((FUnitY) k).toReal)
    (fun k => ((FUnitY) k).retract) (FVacY) (fun k => ((FUnitY) k).unit_retract) (FFixY) (FHutY) (FLawY)
    (Y.copyTestLift b) (Y.copyTestLift_anchorLaw b) (Y.copyTestIncl b) (by kernel_exact Y.copyTestIncl_iso b) ka kb
  have h := H (by kernel_exact Y.testCentre_cross_symm b ka) (by kernel_exact Y.testCentre_cross_symm b kb)
    (by kernel_exact Y.testCentre_cross_rule b ka) (by kernel_exact Y.testCentre_cross_rule b kb)
  kernel_exact h

end RNatCell

end SymPlGH.Evaluation.Odd.Record
