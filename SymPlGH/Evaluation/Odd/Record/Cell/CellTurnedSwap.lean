module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSideHostTurn
public import SymPlGH.Evaluation.Odd.Chains.TensorActTwist
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The native twist exchanges the turned actions of the two blocks of the cell on `d` (Lemmas 15.16 and 15.17)

Section 15 (each block passes the letter by its half-passage, then acts on the right by its `C`-action), Lemma 15.16
(the twisted host of the two vacua; its passage is the cable of the strands), Section 15 (the braid identity of the
strands), Lemmas 15.17 and 15.16 (the twist interchanges the charts of the two blocks).

On the words over the alphabet of the cell, with `κ` the native twist of the two vacua (the passage of the strand
`false` through the vacuum `true`):

* `RNatCell.cellChartCore_twist_mul`: **the twist interchanges the products of the charts of the two blocks into
  `W Wᵛ`**, `(F_f ⊗ F_t) m = κ (F_t ⊗ F_f) m` (`cellChart_twist_mul`, the pad unitors cancelled);
* `RNatCell.cellActD_exchange`: hence the twist exchanges the right `C`-actions of the two blocks on `d`
  (`Chains.capAct_exchange`);
* `RNatCell.cellTurnD_commute`: **the twist exchanges the turned actions of the two blocks on `d`**
  (`Chains.BlockActCommute`): the native twist carries the cable of the strands through `d` in one order to the
  other (`StrandPassages.nativeTwist_flips`), the strands are natural for the right actions
  (`strand_natural_cellActD`), and the passage of the strand `true` through the vacuum `false` is the adjoint of the
  unitary twist;
* `RNatCell.cellSideRUSwap`, `RNatCell.cellSideRUSwap_eq`: the left action of the host on `d` with the blocks in the
  exchanged order (the first block acts first) is the twist followed by the left action `cellSideRU`.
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RNatCell

open SymPlGH.Even.Record

open scoped Notation.ExtCY_2 Notation.LObjY Notation.EActY Notation.EDagY Notation.VacY Notation.ExtY Notation.LiftsY_2
  Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.PassY Notation.StrandY_2 Notation.κY

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

set_option maxHeartbeats 1600000 in
/-- **The twist interchanges the products of the charts of the two blocks into `W Wᵛ`** (Lemmas 15.16 and 15.17):
`(F_f ⊗ F_t) m = κ (F_t ⊗ F_f) m`. -/
theorem cellChartCore_twist_mul :
    (cellChartCore Y false ⊗ₘ cellChartCore Y true) ≫ cellPairMul Y =
      (κY) ≫ (cellChartCore Y true ⊗ₘ cellChartCore Y false) ≫ cellPairMul Y := by
  apply cancel_cellPadUnitors Y
  have hp0 := cellPairMid_padUnitors Y
  rw [cellPairMid_eq_rightAct Y] at hp0
  have hp : (cellPadUnitors Y ⊗ₘ cellPadUnitors Y) ≫ cellMidMul Y = cellPairMul Y ≫ cellPadUnitors Y := hp0
  have tw := cellChart_twist_mul Y
  have hc : ∀ a b : Bool, (cellChartCore Y a ⊗ₘ cellChartCore Y b) ≫ (cellPadUnitors Y ⊗ₘ cellPadUnitors Y) =
      cellChart Y a ⊗ₘ cellChart Y b := fun a b =>
    (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans
      (congrArg₂ (· ⊗ₘ ·) (cellChart_eq_core Y a).symm (cellChart_eq_core Y b).symm)
  have e : ∀ a b : Bool, ((cellChartCore Y a ⊗ₘ cellChartCore Y b) ≫ cellPairMul Y) ≫ cellPadUnitors Y =
      (cellChart Y a ⊗ₘ cellChart Y b) ≫ cellMidMul Y := fun a b =>
    (Category.assoc _ _ _).trans ((congrArg ((cellChartCore Y a ⊗ₘ cellChartCore Y b) ≫ ·) hp.symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ cellMidMul Y) (hc a b))))
  exact (e false true).trans (tw.symm.trans ((congrArg ((κY) ≫ ·) (e true false).symm).trans
    (Category.assoc _ _ _).symm))

set_option maxHeartbeats 1600000 in
/-- **The twist exchanges the right `C`-actions of the two blocks on `d`** (Lemma 15.17): acting by the block `false`
and then by the block `true` is acting through the native twist by the block `true` and then by the block
`false`. -/
theorem cellActD_exchange :
    (α_ (wireListWord Y [true]) (blockWord Y false) (blockWord Y true)).inv ≫
        (cellActD Y false ▷ blockWord Y true) ≫ cellActD Y true =
      (wireListWord Y [true] ◁ (κY)) ≫ (α_ (wireListWord Y [true]) (blockWord Y true) (blockWord Y false)).inv ≫
        (cellActD Y true ▷ blockWord Y false) ≫ cellActD Y false := by
  set_option synthInstance.maxHeartbeats 400000 in
  exact Chains.capAct_exchange (κY) (cellChartCore Y false) (cellChartCore Y true) (cellCapWvW Y)
    (cellActD Y false) (cellActD Y true) (cellActD_eq_cap Y false) (cellActD_eq_cap Y true)
    (cellChartCore_twist_mul Y)

/-- **The native twist followed by the passage of the strand `true` through the vacuum `false` is the identity**:
the passage is the adjoint of the unitary twist. -/
theorem nativeTwist_comp_passTrue : (κY) ≫ (PassY).pass true (blockWord Y false) = 𝟙 _ :=
  (congrArg ((κY) ≫ ·) (cellStrand_true_false_adjoint Y)).trans ((PassY).unitary' false (blockWord Y true))

/-- **The native twist carries the cable of the two strands through `d` in one order to the other** (Section 15). -/
theorem nativeTwist_cable_d :
    ((κY) ▷ wireListWord Y [true]) ≫ ((α_ (blockWord Y true) (blockWord Y false) (wireListWord Y [true])).hom ≫
      (blockWord Y true ◁ blockPassMap Y false true) ≫
      (α_ (blockWord Y true) (wireListWord Y [true]) (blockWord Y false)).inv ≫
      (blockPassMap Y true true ▷ blockWord Y false) ≫
      (α_ (wireListWord Y [true]) (blockWord Y true) (blockWord Y false)).hom) =
    ((α_ (blockWord Y false) (blockWord Y true) (wireListWord Y [true])).hom ≫
      (blockWord Y false ◁ blockPassMap Y true true) ≫
      (α_ (blockWord Y false) (wireListWord Y [true]) (blockWord Y true)).inv ≫
      (blockPassMap Y false true ▷ blockWord Y true) ≫
      (α_ (wireListWord Y [true]) (blockWord Y false) (blockWord Y true)).hom) ≫
      (wireListWord Y [true] ◁ (κY)) :=
  (PassY).nativeTwist_cable (fun p p' T => Detectors.Alpha.liftStrand_braid (D := ExtCY) (S := (ExtCY).side)
    (side := id) (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY)
    (fun k => ((URealY) k).unit_retract) (FixY) (HutY) Y.vacLaw p p' T) (wireListWord Y [true])

variable (hcup : cupWire Y ∈ (EActY).actual)

set_option maxHeartbeats 1600000 in
include hcup in
/-- **The native twist exchanges the turned actions of the two blocks on `d`** (Lemmas 15.16 and 15.17):
`(κ ▷ d) ≫ (the block `false` turned, then the block `true`) = (the block `true` turned, then the block `false`)`. -/
theorem cellTurnD_commute : Chains.BlockActCommute (κY) (cellTurnD Y true) (cellTurnD Y false) := by
  set_option synthInstance.maxHeartbeats 400000 in
  exact Chains.tensorAct_twist_of_cable (blockPassMap Y true true) (blockPassMap Y false true)
    ((PassY).pass true (wireListWord Y [true] ⊗ blockWord Y false))
    ((PassY).pass false (wireListWord Y [true] ⊗ blockWord Y true))
    ((PassY).pass true (blockWord Y false)) (κY) (cellActD Y true) (cellActD Y false)
    ((PassY).tensor true (wireListWord Y [true]) (blockWord Y false)) (strand_natural_cellActD Y true false hcup)
    ((PassY).tensor false (wireListWord Y [true]) (blockWord Y true)) (strand_natural_cellActD Y false true hcup)
    (nativeTwist_cable_d Y) (nativeTwist_comp_passTrue Y) (cellActD_exchange Y)

/-- **The left action of the host on `d` with the blocks in the exchanged order**: the turned action of the first
block, then that of the second. -/
abbrev cellSideRUSwap : (blockWord Y false ⊗ blockWord Y true) ⊗ wireListWord Y [true] ⟶ wireListWord Y [true] :=
  tensorAct (cellTurnD Y false) (cellTurnD Y true)

include hcup in
/-- **The left action of the host on `d` with the blocks exchanged is the native twist followed by `cellSideRU`**
(Lemmas 15.16 and 15.17). -/
theorem cellSideRUSwap_eq : ((κY) ▷ wireListWord Y [true]) ≫ cellSideRU Y = cellSideRUSwap Y :=
  cellTurnD_commute Y hcup

end RNatCell

end SymPlGH.Evaluation.Odd.Record
