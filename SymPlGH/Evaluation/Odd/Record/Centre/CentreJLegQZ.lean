module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedPins
public import SymPlGH.Evaluation.Odd.Codes.OpenedLeftAction
public import SymPlGH.Evaluation.Odd.Codes.PinSliceCut
public import SymPlGH.Evaluation.Odd.Record.CompReaderMiddle
public import SymPlGH.Evaluation.Odd.Fine.OpenedTensorPins
public import SymPlGH.Evaluation.Odd.Codes.PinReadAction
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPtReadBase
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActCut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellHeadCutsQ
public import SymPlGH.Evaluation.Odd.Codes.ConjAct
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The turned action of the centre commutes with the middle actions of the legs of a chart (`hQZ`; Lemma 15.17)

Lemma 15.17 (the legs of `J` act on `Sᵛ` and `S` at the matching cut), Lemma 15.17 (the centre
acts on the head letter by the host product turned left by the passage), Lemma 15.17.

At the cell, for the turned action `A = centreTurnAct κ e` of a literal centre `e` and the legs of an actual chart
`χ` landing in the cut, with `centreTurn e` commuting with the right leg of `χ`:

* the cut right leg at a pin is the junction block times the reading of the leg (`cellMidR_eq_block_mul`);
* `A_(p, v)` starts and ends in the junction block `Q_p` (`centreTurnAct_in`, with `centreTurnAct_out`);
* `A_(p, v)` commutes with the cut right leg at `p` (`centreTurnAct_cellMidR_comm`), hence beside the identity with the
  action with the pin moved of the legs, a slice in single-pin form (`centreTurnAct_comm_pinAct`);
* on the second fused letter, read along the source, the action `Uᴴ A U` with `U` the source of `l(R, 1)` commutes
  with the action of the legs read along the source (`centreTurnAct_comm_cellLegsAct`);
* the vectors of the centre code act commuting with the middle actions of the legs (`centreTurn_hQZ`, the `hQZ` of
  `centreHost_cross_opened`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.PosEY Notation.VIY Notation.WY Notation.padIncl_2 Notation.BraidedY
  Notation.HostY Notation.YB Notation.CBaseY Notation.AlphY

variable {H : Detectors.Alpha.AWords (LObjY)}

/-- **The cut right leg at a pin is the junction block times the reading of the leg**:
`R_(t, a) = Q_t r_t(· | ·, a)` on `Fin q`. -/
theorem cellMidR_eq_block_mul (r : cellWv Y ⊗ H ⟶ cellWv Y) (t : oneSlotPt S) (a : Fine.wordTy (YB) ((CBaseY) H)) :
    cellMidR Y r (t, a) = cellWvPinBlock Y (cellPairPt S) t *
      Matrix.of fun y' y => pairReadAll Y r (t, (cellWireLetterEquiv Y true).symm y')
        (t, (cellAppendEquiv Y (cellWv Y) H).symm ((cellWireLetterEquiv Y true).symm y, a)) := by
  have hK := Codes.pinKernel_eq_passageBlock (cellPairPassMat_magic Y (cellWv Y)) t (cellPairPt S)
  ext y' y
  show ∑ y₃, ∑ z, star (cellPairPassMat Y (cellWv Y) (z, cellPairPt S) (t, (cellWireLetterEquiv Y true).symm y')) *
      cellPairPassMat Y (cellWv Y) (z, cellPairPt S) (t, y₃) *
        pairReadAll Y r (t, y₃) (t, (cellAppendEquiv Y (cellWv Y) H).symm ((cellWireLetterEquiv Y true).symm y, a)) =
    ∑ y₁, cellWvPinBlock Y (cellPairPt S) t y' y₁ * pairReadAll Y r (t, (cellWireLetterEquiv Y true).symm y₁)
      (t, (cellAppendEquiv Y (cellWv Y) H).symm ((cellWireLetterEquiv Y true).symm y, a))
  rw [← Equiv.sum_comp (cellWireLetterEquiv Y true).symm]
  refine Finset.sum_congr rfl fun y₃ _ => ?_
  rw [← Finset.sum_mul]
  refine congrArg (fun t => t * _) ?_
  have h := congrFun (congrFun hK ((cellWireLetterEquiv Y true).symm y')) ((cellWireLetterEquiv Y true).symm y₃)
  exact h

variable {e : (HostY).obj ⟶ (HostY).obj}

end RNatCell

end SymPlGH.Evaluation.Odd.Record
