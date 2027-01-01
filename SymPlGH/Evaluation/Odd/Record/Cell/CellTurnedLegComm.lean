module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedActs
public import SymPlGH.Evaluation.Odd.Chains.TurnedLeftComm
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The turned block actions of the host on `d` commute with a right leg (Lemma 15.17)

Lemma 15.17 (a vacuum acts by its right action turned left by the passage),
Section 15 (the passages of the vacuum strands are natural for the structural maps).

At the cell (`RNatCell`), the turned left action `cellTurnD b` of the block `b` on the letter `d` is the passage of the
vacuum strand `b` through `d` followed by the right action of the block. It commutes with a right leg `r : d ⊗ H → d`
(`cellTurnD_leftRightComm`) when the strand passage is natural for `r` and the right action of the block crosses `r`
through the passage of the strand over `H`. Then so does the turned left action of the host, the two blocks in turn
after a host map `e` (`cellSide_leftRightComm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)


local notation "LObjY" => cellLObj Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

open scoped Notation.VacY Notation.ExtY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2
  Notation.PassY

/-- **The turned left action of a block on `d` commutes with a right leg** (Lemma 15.17): when the passage
of the vacuum strand `b` is natural for the leg and the right action of the block crosses the leg through the passage of
the strand over `H`. -/
theorem cellTurnD_leftRightComm (b : Bool) {H : Detectors.Alpha.AWords (LObjY)}
    (r : wireListWord Y [true] ⊗ H ⟶ wireListWord Y [true])
    (hnat : (Chains.StrandPassages.X (PassY) b).Natural r)
    (hcross : (α_ (wireListWord Y [true]) (blockWord Y b) H).hom ≫ (wireListWord Y [true] ◁ (PassY).pass b H) ≫
      (α_ (wireListWord Y [true]) H (blockWord Y b)).inv ≫ (r ▷ blockWord Y b) ≫ cellActD Y b =
        (cellActD Y b ▷ H) ≫ r) :
    Chains.LeftRightComm (cellTurnD Y b) r :=
  Chains.turned_leftRightComm _ _ _ _ r ((PassY).tensor b _ _) hnat hcross

/-- **The turned left action of the host on `d`, the two blocks in turn after a host map `e`, commutes with a right
leg** whose commutation holds for both blocks. -/
theorem cellSide_leftRightComm {H : Detectors.Alpha.AWords (LObjY)}
    (r : wireListWord Y [true] ⊗ H ⟶ wireListWord Y [true])
    (h : ∀ b, Chains.LeftRightComm (cellTurnD Y b) r)
    (e : blockWord Y true ⊗ blockWord Y false ⟶ blockWord Y true ⊗ blockWord Y false) :
    Chains.LeftRightComm ((e ▷ wireListWord Y [true]) ≫ tensorAct (cellTurnD Y true) (cellTurnD Y false)) r :=
  Chains.whiskerRight_comp_leftComm (Chains.tensorAct_leftComm (h true) (h false)) e

end RNatCell

end SymPlGH.Evaluation.Odd.Record
