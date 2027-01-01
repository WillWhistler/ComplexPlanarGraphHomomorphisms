module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeFamily
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPDDFull
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The projection rule over the whole bank for the detector family of the lifts at the cell (Section 15)

See Section 15.

* `DetectorFamily.natural_of_projRule`: **a map of words whose realization is an idempotent of a class for which the
  cabled passages of the detectors satisfy the projection rule is natural for every detector**;
* `codeLifts_projRule_full`: the word passages of the vacuum lifts and of the total-zero lifts `P_DD` at the cell
  satisfy the projection rule for the idempotent maps supported over the whole bank (`cellVacLift_projRule_full`,
  `cellPDDLift_projRule_full`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha.DetectorFamily

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {D : ChainData d act} {L : Type} {A : Realized D L} (F : DetectorFamily A)

end SymPlGH.Evaluation.Odd.Detectors.Alpha.DetectorFamily

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.FullCY
set_option hygiene false in
local notation "vacRuleY" => cellVacLift_projRule_full Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
  (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR)
  Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer
set_option hygiene false in
local notation "pddRuleY" => cellPDDLift_projRule_full Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
  (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR)
  Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer

set_option maxHeartbeats 400000 in
/-- **The projection rule of the lifts at the cell over the whole bank** (Section 15): the word passage of each vacuum
lift and each total-zero lift `P_DD` is natural for every idempotent map of words in the wire supported over the whole
bank. -/
theorem codeLifts_projRule_full : ∀ (x : Bool ⊕ Bool) (T : List Bool) (A : (ExtCY).wordObj T ⟶ (ExtCY).wordObj T),
    A ∈ (FullCY).actual → A ≫ A = A → WordNatural (Y.codeLifts x).wordPassage A
  | .inl b, _, A, hA, idem => by
    have h := (vacRuleY) b hA 1 (by rw [one_smul]; exact idem)
    rwa [one_smul] at h
  | .inr b, _, A, hA, idem => by
    have h := (pddRuleY) b hA 1 (by rw [one_smul]; exact idem)
    rwa [one_smul] at h

end RNatCell

end SymPlGH.Evaluation.Odd.Record
