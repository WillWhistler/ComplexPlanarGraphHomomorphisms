module

public import SymPlGH.Problem.BlackFace.BlackFaceSquareCharts
public import SymPlGH.Problem.BlackFace.BlackFaceFineRecovery

/-!
# The literal signed square coupon in the checkerboard

The marked source bundle uses two parallel edges. On the
represented inverse class vectors its exact field table yields
the representative square kernel. All previous field and
edge scaling is carried by that kernel.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Envelope SymPlGH.TwoSorted FieldReaderCycle
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.CheckerboardSiteCoupon
open SymPlGH SymPlGH.Bridge
open SymPlGH.Reduction.Exact
open scoped Classical BigOperators Matrix

def numberSquareClasses {C I K : Type} [Finite C] [Field K] (rows : C → I → K) :
    FieldReaderClass rows ≃ Fin (Nat.card (FieldReaderClass rows)) := by
  let _ : Fintype (FieldReaderClass rows) := Fintype.ofFinite _
  exact (Fintype.equivFin _).trans (finCongr Nat.card_eq_fintype_card.symm)

variable {q : ℕ} {P Q : Presentation q q} {S : ResiduePalette Q}
    {left_grade right_grade leaf : S.PortCurrent}
    {left : CheckerboardSiteCouponMenu S false false left_grade leaf}
    {right : CheckerboardSiteCouponMenu S true false right_grade leaf}
    (leftRead : FineSiteRead left) (rightRead : FineSiteRead right)

variable (conj : P.field.K →+* P.field.K)
    (leftChart : FieldReaderClassChart conj (leftSquareRows P) q)
    (rightChart : FieldReaderClassChart conj (rightSquareRows P) q)
    (embed : P.field.K →+* Q.field.K) (edgeScalar : Q.field.K)
    (targetBlock : ∀ x y, Q.block x y = edgeScalar * embed (P.block x y))
    (leftScale rightScale : Q.field.K)

abbrev BlackFaceFineSquareSource.rowsL := leftSquareRows P
open BlackFaceFineSquareSource
abbrev rowsR := rightSquareRows P
abbrev phaseL := fieldReaderPhase conj (rowsL (P := P)) q
abbrev phaseR := fieldReaderPhase conj (rowsR (P := P)) q

variable
    (leftPhase : ∀ x, checkerboardFineLeftPhase leftRead x = embed (phaseL conj x))
    (rightPhase : ∀ y, checkerboardFineRightPhase rightRead y = embed (phaseR conj y))
    (leftArm : ∀ a x, checkerboardFineLeftArm leftRead a x =
      if fieldReaderClass (rowsL (P := P)) x = fieldReaderClass (rowsL (P := P)) a
      then leftScale * embed (conj (phaseL conj x)) else 0)
    (rightArm : ∀ y b, checkerboardFineRightArm rightRead y b =
      if fieldReaderClass (rowsR (P := P)) y = fieldReaderClass (rowsR (P := P)) b
      then rightScale * embed (conj (phaseR conj y)) else 0)

include targetBlock leftPhase rightPhase leftArm rightArm in
/-- Use the exact two-edge operator and the original numbered
square class fibres. The two physical arm laws are the inverse
class-vector entries on their respective shores. -/
def checkerboardSignedClassReadOfSquareCharts :
    CheckerboardSignedClassRead leftRead rightRead (markedSourceTurnBundle S 2) where
  leftSize := Nat.card (FieldReaderClass (rowsL (P := P)))
  rightSize := Nat.card (FieldReaderClass (rowsR (P := P)))
  leftOf := numberSquareClasses (rowsL (P := P)) ∘ fieldReaderClass (rowsL (P := P))
  rightOf := numberSquareClasses (rowsR (P := P)) ∘ fieldReaderClass (rowsR (P := P))
  leftCount := leftChart.width
  rightCount := rightChart.width
  left_width := leftChart.numberedFibre_card (numberSquareClasses _)
  right_width := rightChart.numberedFibre_card (numberSquareClasses _)
  LeftLive := fun x => (leftPhase x).trans_ne (leftChart.mappedPhase_ne_zero embed x)
  RightLive := fun y => (rightPhase y).trans_ne (rightChart.mappedPhase_ne_zero embed y)
  leftScale := leftScale
  rightScale := rightScale
  edgeScale := 1
  core := fun i j => edgeScalar^2 * embed (checkerboardSquareRepresentativeBlock
    ((numberSquareClasses (rowsL (P := P))).symm i) ((numberSquareClasses (rowsR (P := P))).symm j))
  leftArmRead a x := by
    rw [leftArm,leftPhase,leftChart.mappedConjugatePhase_eq_inv embed]
    simp only [Function.comp_apply,Equiv.apply_eq_iff_eq]
  rightArmRead y b := by
    rw [rightArm,rightPhase,rightChart.mappedConjugatePhase_eq_inv embed]
    simp only [Function.comp_apply,Equiv.apply_eq_iff_eq]
  edgeRead x y := by
    rw [markedSourceTurnBundle_table,one_mul,leftPhase,rightPhase]
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    exact (checkerboardSquareGauge_of_scaled_charts conj leftChart rightChart embed edgeScalar targetBlock x y).symm

local notation "Read" => checkerboardSignedClassReadOfSquareCharts leftRead rightRead conj leftChart rightChart
  embed edgeScalar targetBlock leftScale rightScale leftPhase rightPhase leftArm rightArm

variable (S)

variable (cap : ResidueBoundaryGadget S (fun _ : Fin 2 => false))
    (perLeft : shoreComponent S false left_grade = -2)
    (perRight : shoreComponent S true right_grade = -2)
    (compensated : ∀ j : Fin 2, S.CurrentNeutral false
      (cap.portCurrent j + (if j = 0 then leaf else -leaf)))
    (faceScale : Q.field.K)
    (capRead : ∀ x y : Fin q, cap.tensor ![.inl x,.inl y] = faceScale * (if x = y then 1 else 0))
    (leftPrimal : ∀ x y : Fin q, leftRead.primal ⟨.inl x,rfl⟩ (.inl y) = if y = x then 1 else 0)
    (leftDual : ∀ x y : Fin q, leftRead.dual ⟨.inl x,rfl⟩ (.inl y) = if y = x then 1 else 0)
    (normalizer : Q.field.K)
    (primalRead : ∀ x y, normalizer * checkerboardFinePrimal rightRead x y = Q.block x y)
    (dualRead : ∀ x y, normalizer * checkerboardFineDual rightRead x y * Q.block x y = 1)
    (leftMenu rightMenu : CheckerboardLocalScaleMenu Q.field.toValueCodecPresentation)
    (leftScales : CheckerboardFineScalePrograms leftRead leftMenu)
    (rightScales : CheckerboardFineScalePrograms rightRead rightMenu)
    (siteLive : ∀ (input : EvenCheckerboardInput S) v,
      checkerboardFineSiteScalar leftRead rightRead input.val v ≠ 0)
    (LeftLive : leftScale ≠ 0) (RightLive : rightScale ≠ 0) (faceLive : faceScale ≠ 0)

private abbrev valueBits := valueBitEncoding Q.field.toValueCodecPresentation

end SymPlGH.Record
