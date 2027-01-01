module

public import SymPlGH.Paper.Section15CutsTestStrandCell
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyOld
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamRightLaws
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamLiftsActual
public import SymPlGH.Util.KernelRefl

/-!
# Section 15.12, clause (T0) at the cell: the total-zero lift of the test of a side among the lifts of all the shores

Lemma 15.16 (the anchor law of the word passages of a total-zero lift), clause (T0) of Theorem 15.20.

* `copyTestLift b`: **the total-zero lift `P_DD` at the shore of the side `b` of the cell**, among the lifts of all the
  shores at the position pair of the cell;
* `copyTestLift_anchorLaw`: **the anchor law of its word passages** (`famLift_anchorLaw` at the shore of the side).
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

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped RNatCell.Notation.FExtY RNatCell.Notation.FSidesY RNatCell.Notation.FUnitY RNatCell.Notation.FVacY
  RNatCell.Notation.FObjY RNatCell.Notation.FFixY RNatCell.Notation.FHutY
  RNatCell.Notation.LiftF RNatCell.Notation.c0Y RNatCell.Notation.FmY RNatCell.Notation.ActF


/-- **The total-zero lift `P_DD` at the shore of the side `b` of the cell**, among the lifts of all the shores. -/
abbrev copyTestLift (b : Bool) : Detectors.TotalZeroLift ((FSidesY) (cellLiftSide Y.M Y.O (cellPair₀ Y) b)) :=
  Y.M.famLift Y.d Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL)
    (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
    (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (ActF)
    (famRangeM Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole
      Y.O.res Y.M.AR)
      (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
      (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep
      Y.roots Y.hw)
    (famCup_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
      (cpass_whole Y.O.res Y.M.AR)
      (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
      (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep
      Y.roots Y.hw
      (Prod.snd (cellPair₀ Y)))
    (famCap_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
      (cpass_whole Y.O.res Y.M.AR)
      (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
      (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep
      Y.roots Y.hw
      (Prod.snd (cellPair₀ Y)))
    (famSeed_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
      (cpass_whole Y.O.res Y.M.AR)
      (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
      (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep
      Y.roots Y.hw
      (Prod.snd (cellPair₀ Y)))
    (famZL_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
      (cpass_whole Y.O.res Y.M.AR)
      (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
      (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep
      Y.roots Y.hw)
    (famZR_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
      (cpass_whole Y.O.res Y.M.AR)
      (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
      (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep
      Y.roots Y.hw)
    (fam_shore_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
      (cpass_whole Y.O.res Y.M.AR)
      (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
      (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep
      Y.roots Y.hw)
    (pairAct_finite Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
      (cpass_whole Y.O.res Y.M.AR)
      (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
      (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep
      Y.roots) (cellPair₀ Y)
    (famHb Y.M Y.xfer Y.d Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole
      Y.O.res Y.M.AR)
      (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
      (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep
      Y.roots Y.hw (cellPair₀ Y))
    (cellLiftSide Y.M Y.O (cellPair₀ Y) b)


/-- The anchor law of the word passages of the lift `P_DD` at the shore of the side `b` (Lemma 15.16):
`famLift_anchorLaw` at the shore of the side, its type agreeing with that of the statement by unfolding. -/
theorem copyTestLift_anchorLaw (b : Bool) : Detectors.Alpha.AnchorLaw (Y.copyTestLift b).wordPassage := by
  kernel_exact famLift_anchorLaw Y.M Y.xfer Y.d Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv (cellPair₀ Y) Y.lxfer (cellLiftSide Y.M Y.O (cellPair₀
      Y) b)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
