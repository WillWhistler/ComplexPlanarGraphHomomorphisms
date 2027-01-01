module

public import SymPlGH.Evaluation.Odd.Record.R.RNatCell
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPDDLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The detector family of the vacuum lifts and the total-zero lifts at the cell (Lemmas 15.16 and 15.17)

Lemma 15.16 (the anchor rule of the word passages of a lift), Lemma 15.16 (the realized
alphabet of the lifts and their crossings), Lemma 15.17.

At the cell of a support pair (`RNatCell`), the lifts of the two probes are the one-letter vacuum lifts (`inl`) and
the total-zero lifts `P_DD` on the squares of the probes (`inr`):

* `codeLifts`, `codeLifts_fix`, `codeLifts_anchorLaw`: the lifts, their projections fixing the tensors of units
  (`cellLastLift_fix`, `cellPDDLift_fix`) and their anchor laws (`RNatCell.vacLaw`, `cellPDDLift_anchorLaw`);
* `cellCodeAlphabet`: **the realized alphabet of the wires, the two probes and the four lifts**;
* `cellCodeFamily`: **the detector family of the four lifts**, whose passages are natural for every detector
  (`DetectorFamily.pass_natural`).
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
local notation "VLift" => cellVacLift Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

set_option hygiene false in
local notation "PLift" => cellPDDLift Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

/-- **The lifts of the two probes at the cell**: the one-letter vacuum lifts (`inl`) and the total-zero lifts
`P_DD` on the squares of the probes (`inr`). -/
def codeLifts : ∀ x : Bool ⊕ Bool, TotalZeroLift ((ExtCY).side (Sum.elim id id x))
  | .inl b => (VLift) b
  | .inr b => (PLift) b

/-- The projections of the lifts at the cell fix the tensors of the units. -/
theorem codeLifts_fix : ∀ x : Bool ⊕ Bool,
    ((ExtCY).side (Sum.elim id id x)).unitPow (Y.codeLifts x).n ≫ (Y.codeLifts x).proj =
      ((ExtCY).side (Sum.elim id id x)).unitPow (Y.codeLifts x).n
  | .inl b => cellLastLift_fix Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw b
  | .inr b => cellPDDLift_fix Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw b

/-- **The anchor laws of the word passages of the lifts at the cell** (Lemma 15.16). -/
theorem codeLifts_anchorLaw : ∀ x : Bool ⊕ Bool, Detectors.Alpha.AnchorLaw (Y.codeLifts x).wordPassage
  | .inl b => Y.vacLaw b
  | .inr b => cellPDDLift_anchorLaw Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer b

/-- **The realized alphabet of the wires, the two probes and the four lifts at the cell** (Lemmas 15.16 and 15.17): the
wires `W`, `Wᵛ`, the two probes realized by their units in `Wᵛ W Wᵛ W`, the one-letter vacuum lifts and the
total-zero lifts of the two probes. -/
noncomputable abbrev cellCodeAlphabet :=
  Detectors.Alpha.liftAlphabet (D := ExtCY) (S := (ExtCY).side) (side := Sum.elim id id)
    (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) Y.codeLifts (fun k => ((UReal) k).unit_retract)
    Y.codeLifts_fix

/-- **The detector family of the four lifts at the cell** (for Lemma 15.17). -/
noncomputable abbrev cellCodeFamily :=
  Detectors.Alpha.liftFamily (D := ExtCY) (S := (ExtCY).side) (side := Sum.elim id id)
    (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) Y.codeLifts (fun k => ((UReal) k).unit_retract)
    Y.codeLifts_fix
    (cellHut Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw)
    Y.codeLifts_anchorLaw

end RNatCell

end SymPlGH.Evaluation.Odd.Record
