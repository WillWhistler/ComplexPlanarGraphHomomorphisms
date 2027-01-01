module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsMidCollapse
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsSliceRHS
public import SymPlGH.Evaluation.Odd.Record.PassCupAdjoint
public import SymPlGH.Evaluation.Odd.Record.MidSliceDagger
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The slice identity of the middle action of the legs of a chart at the first fused letter (Lemma 15.17)

Lemmas 13.19 and 15.17.

Let the copy of the comparison code at the first fused letter be read on its points `(t', w)` of the opened word with
the weights `r cup(z', h') emb((t', w), h')`, its pins moved through `Wᵛ` by the adjoint pin blocks `B_(t' t)†` and its
code coordinate `z'` by the adjoint blocks `T(z', z)†` of the half-passage `T` of the comparison code through the left
carrier `W_(N−1)` of the last kept grade. The adjoint blocks bent by the cup are the blocks
(`FrobPassLaws.cup_adj_blocks`), and `T` is the passage of the code through the first letter of the pair `0`
(`RNatCell.pairFirst_zero_passN`). So the action in the middle of the legs at the pin `t`, read on that moved state, is
`(r / c)` times the head slices at `t` times the adjoint slice at `z` of the action of the comparison code by the legs
scaled by `c` (`RNatCell.legsMidSlice_zero`): the slice identity of Lemma 15.17 in the coordinates of the pair word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.AlphY Notation.PosEY


/-- **The passage of a new code through the first letter of the pair `0` is its half-passage through the left carrier
of the last kept grade.** -/
theorem pairFirst_zero_passN (N : FrobNewCodes S) (t : N.τ) :
    (pairFirstCarrier period N.V' N.W' 0).pass (Sum.inr t) = (N.passW (Charged.KeptGrade.last period)).pass t := by
  have e := N.chargedSel_pass_inr
    (Charged.dletter period (decide ((0 : Fin 2) = 1)) (ExpansionTable.pairDeg period (decide ((0 : Fin 2) = 1))))
    (Charged.isKeptD_pairDeg period _) t
  refine e.trans ?_
  unfold chargedSel
  have hd : decide ((0 : Fin 2) = 1) = false := rfl
  have hv : ((ExpansionTable.pairDeg period false : Degree period).charge).val = (Charged.KeptGrade.last period).1 := by
    show ((Degree.negOne : Degree period).charge).val = period - 1
    rw [Degree.charge_negOne]
    exact Charged.negOne_val period
  simp only [Charged.chargeOf_dletter, Charged.letterEquiv_letter, hd, Bool.false_eq_true, ite_false]
  rw [hv, FrobNewCodes.passW'_kept]

variable {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt)

/-- **The slice identity of the middle action of the legs of a chart at the first fused letter** (Lemma 15.17): the
action in the middle of the legs at the pin `t`, read on the state with the weights `r cup(z', h') emb((t', w), h')`
moved through `Wᵛ` by the adjoint pin blocks and the adjoint blocks of the comparison code, is `(r / c)` times the head
slices at `t` times the adjoint slice at `z` of the action of the comparison code by the legs scaled by `c`. -/
theorem legsMidSlice_zero {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y)
    (hw : ∀ j, (Dt (RNatSort.comp j)).word = keptWord Y (H ⊗ H)) {c : ℂ} (hc : c ≠ 0)
    (hχ : χ.hom ∈ (EActY).actual) (hH : cellWireWords Y H)
    (hz : (AlphY).realize (cellLegL Y χ).hom ≫ lact (PosEY) _ = (AlphY).realize (cellLegL Y χ).hom)
    (hρ : ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp 0))).PlaceAction
      (openedPointAction Dt L (fun j x => c • Y.cellLegsAct Dt χ hw j x) 0))
    (r : ℂ) (t : oneSlotPt S) (z : (Dt (RNatSort.comp 0)).code.H) :
    ∑ t', ∑ w : WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y (H ⊗ H)),
      ∑ p : (Dt (RNatSort.comp 0)).code.H × (Dt (RNatSort.comp 0)).code.H,
        (r * ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp 0))).cup p.1 p.2 *
          (Dt (RNatSort.comp 0)).emb (cast (congrArg (openedIdx S) (hw 0)).symm (t', w)) p.2) •
        (cellMidAct Y (cellLegR Y χ) (cellLegL Y χ) (t, w) *
          (((cellWvPinBlock Y t' t)ᴴ *
            (passageBlock (((openedNewCodes Dt L).passW (Charged.KeptGrade.last period)).pass (RNatSort.comp 0))
              p.1 z)ᴴ) ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))) =
      (r / c) • ((placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false 0) t.1)ᴴ *
        (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true 0) t.2)ᴴ *
        (placeSlice (openedPointAction Dt L (fun j x => c • Y.cellLegsAct Dt χ hw j x) 0) z)ᴴ) := by
  have hTL := ((openedNewCodes Dt L).passW (Charged.KeptGrade.last period)).laws (RNatSort.comp 0)
  have hSL : ∀ s w, ((placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false 0) t.1)ᴴ *
      (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true 0) t.2)ᴴ) *
        cellMidAct Y (cellLegR Y χ) (cellLegL Y χ) (s, w) =
      if s = t then cellMidAct Y (cellLegR Y χ) (cellLegL Y χ) (t, w) else 0 := fun s w =>
    headSlices_mul_cellMidAct Y L hH hH (cellLegR_actual Y hχ) (cellLegL_actual Y hχ) hz t s w
  have hθ : ∀ c', placeSlice (openedPointAction Dt L (fun j x => c • Y.cellLegsAct Dt χ hw j x) 0) c' =
      ∑ y, (∑ x : openedIdx S (keptWord Y (H ⊗ H)),
        (Dt (RNatSort.comp 0)).emb (cast (congrArg (openedIdx S) (hw 0)).symm x) y • (c • ∑ s,
          cellMidAct Y (cellLegR Y χ) (cellLegL Y χ) (s, x.2) *
            ((cellWvPinBlock Y x.1 s)ᴴ ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)))) *
        (passageBlock (((openedNewCodes Dt L).passW (Charged.KeptGrade.last period)).pass (RNatSort.comp 0)) y c' ⊗ₖ
          (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) := by
    intro c'
    refine (placeSlice_legsPointAction_zero Y L χ hw c hχ c').trans ?_
    refine Finset.sum_congr rfl fun y _ => ?_
    have hp : passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass
        (Sum.inr (RNatSort.comp 0))) y c' =
        passageBlock (((openedNewCodes Dt L).passW (Charged.KeptGrade.last period)).pass (RNatSort.comp 0)) y c' := by
      exact congrArg (fun T => passageBlock T y c') (pairFirst_zero_passN (openedNewCodes Dt L) (RNatSort.comp 0))
    refine congrArg₂ HMul.hMul ?_ (congrArg (fun M => M ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) hp)
    exact Fintype.sum_equiv (Equiv.cast (congrArg (openedIdx S) (hw 0))) _ _ fun x => by
      simp only [Equiv.cast_apply, cast_cast, cast_eq]
  have e := midSlice_cup_dagger (fun s w => cellMidAct Y (cellLegR Y χ) (cellLegL Y χ) (s, w)) (cellWvPinBlock Y)
    (fun x y => (Dt (RNatSort.comp 0)).emb (cast (congrArg (openedIdx S) (hw 0)).symm x) y)
    (fun t => (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false 0) t.1)ᴴ *
      (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true 0) t.2)ᴴ) t hSL
    (((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp 0))).cup)
    (fun a b => passageBlock (((openedNewCodes Dt L).passW (Charged.KeptGrade.last period)).pass (RNatSort.comp 0))
      a b)
    (FrobPassLaws.cup_adj_blocks hTL)
    (fun c' => placeSlice (openedPointAction Dt L (fun j x => c • Y.cellLegsAct Dt χ hw j x) 0) c') hc hθ z
    (hρ.dagger z) r
  exact e

end RNatCell

end SymPlGH.Evaluation.Odd.Record
