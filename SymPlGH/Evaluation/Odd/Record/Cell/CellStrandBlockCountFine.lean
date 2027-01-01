module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandBlockCount
public import SymPlGH.Evaluation.Odd.Selection.SuperComparison
public import SymPlGH.Evaluation.Odd.Selection.CutRepresentation
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostColumnRead
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJVacReadsCell
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJScales
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The block count on the strand from the vacuum blocks of a fine cut (Lemma 15.17)

Lemma 15.17 (the graded-simple blocks `B_i` of the vacuum `B = C_0` all have one
dimension `d_B`), Section 15.

* `RNatCell.hostDB_eq_fineCut`: the block dimension of the host of the cell is that of the vacuum of every fine cut
  of the conjugate-mirror datum (`cellJdB_eq` with the passages of the vacuum lifts read at the cell,
  `RNatCell.cellJVacReads`), when the padded unit has a coordinate;
* `RNatCell.cellStrand_blockCount_of_fineCut`: for the matching cut of such a fine cut carried to the strand of the
  cell, block units of the cut whose parts `p_a C_0` all have the block dimension of the vacuum of the fine cut number
  `r_j`, the block count of every nonzero component `o_j` of the identity of the cell.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Evaluation.Odd.Selection SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

attribute [local instance] StrandComponent.positionGroup

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.CentresOneY Notation.PJY_2

set_option backward.isDefEq.respectTransparency.types false in
/-- **The block dimension of the host of the cell is that of the vacuum of a fine cut** of the conjugate-mirror
datum (Lemma 15.17), when the padded unit has a coordinate. -/
theorem hostDB_eq_fineCut (c₀ : FineCut Y.d.conjMirror)
    (hY : Detectors.PaddingPresentations.UnitNonempty (Detectors.PaddingPresentations.tensor
      (Detectors.PaddingPresentations.tensor (PJY true) (PJY false))
      (Detectors.PaddingPresentations.tensor (PJY true) (PJY false)))) :
    ((Y.hostDB : ℕ) : ℝ) = c₀.vacuum.V.dB := by
  have hv := Y.cellJVacReads
  exact cellJdB_eq Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer c₀ hv.tt hv.tf hv.ft hv.ff hY

/-- **The scales of a fine cut of the conjugate-mirror datum are `s_T s_F`** at the vacuum scales of the
cell. -/
theorem scales_fineCut (c₀ : FineCut Y.d.conjMirror) :
    c₀.strands.KR.s * c₀.strands.KL.s = cellVacScale Y.M Y.d true * cellVacScale Y.M Y.d false :=
  (congrArg₂ (· * ·) (cellVacScale_eq_strand Y.M Y.d.conjMirror c₀ true)
    (cellVacScale_eq_strand Y.M Y.d.conjMirror c₀ false)).symm

end RNatCell

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.CentresOneY

end RNatCell

end SymPlGH.Evaluation.Odd.Record
