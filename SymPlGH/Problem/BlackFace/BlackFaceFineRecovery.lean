module

public import SymPlGH.Problem.BlackFace.BlackFaceFineClosedScalar
public import SymPlGH.Problem.BlackFace.BlackFaceEvenPublicRecovery
public import SymPlGH.Problem.BlackFace.BlackFaceFineSiteLedger
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# Exact recovery from the native checkerboard query

The physical signed and face contractions recover the original
value through the square gauge and the computed coupon scales.
The public reduction chooses a black seed and evaluates edgeless
inputs directly from their original mark words.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Bridge SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Record.CheckerboardSiteCoupon
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {left_grade right_grade leaf edgeIn edgeOut : R.PortCurrent}
    {left : CheckerboardSiteCouponMenu R false false left_grade leaf}
    {right : CheckerboardSiteCouponMenu R true false right_grade leaf}
    (leftRead : FineSiteRead left) (rightRead : FineSiteRead right)
    (edge : MarkedRectangularOperator R (fun _ : Fin 1 => true) (fun _ : Fin 1 => false)
      (fun _ => edgeIn) (fun _ => edgeOut))
    (cap : ResidueBoundaryGadget R (fun _ : Fin 2 => false))
    (perLeft : shoreComponent R false left_grade = -2)
    (perRight : shoreComponent R true right_grade = -2)
    (compensated : ∀ j : Fin 2, R.CurrentNeutral false
      (cap.portCurrent j + (if j = 0 then leaf else -leaf)))
    (signedLeft : R.CurrentNeutral false (left_grade + edgeOut))
    (signedRight : R.CurrentNeutral true (right_grade - edgeIn))
    (faceScale : P.field.K)
    (capRead : ∀ x y : Fin l, cap.tensor ![.inl x,.inl y] = faceScale * (if x = y then 1 else 0))
    (leftPrimal : ∀ x y : Fin l, leftRead.primal ⟨.inl x,rfl⟩ (.inl y) = if y = x then 1 else 0)
    (leftDual : ∀ x y : Fin l, leftRead.dual ⟨.inl x,rfl⟩ (.inl y) = if y = x then 1 else 0)
    (C : CheckerboardSignedClassRead leftRead rightRead edge)
    (normalizer : P.field.K)
    (primalRead : ∀ x y, normalizer * checkerboardFinePrimal rightRead x y = P.block x y)
    (dualRead : ∀ x y, normalizer * checkerboardFineDual rightRead x y * P.block x y = 1)
    (squareGauge : ∀ x y, checkerboardFineLeftPhase leftRead x * checkerboardFineRightPhase rightRead y *
      C.kernel x y = P.block x y ^ 2)

abbrev BlackFaceFineRecovery.field := P.field.toValueCodecPresentation
open BlackFaceFineRecovery
private abbrev V := valueBitEncoding (field (P := P))
private abbrev graph (input : EvenCheckerboardInput R) := input.val.source.graph
private abbrev compile := checkerboardNativeSeededQueryProgram left right edge cap perLeft perRight compensated signedLeft signedRight

private theorem source_well (input : EvenCheckerboardInput R) :
    (publicBlockFaceMap (graph input)).WellFormed := by
  let original := (graph input).toOrdinaryInput
  exact (original.val.computedMap_isPlanar (Classical.choose original.property)
    (Classical.choose_spec original.property)).1

variable (leftMenu rightMenu : CheckerboardLocalScaleMenu (field (P := P)))
    (leftScales : CheckerboardFineScalePrograms leftRead leftMenu)
    (rightScales : CheckerboardFineScalePrograms rightRead rightMenu)
    (siteLive : ∀ (input : EvenCheckerboardInput R) v,
      checkerboardFineSiteScalar leftRead rightRead input.val v ≠ 0)
    (signedLive : C.scale ≠ 0) (faceLive : faceScale ≠ 0)

private def decode :
    Program (EvenCheckerboardInput R × (field (P := P)).K) (field (P := P)).K
      (prodBitEncoding (evenCheckerboardInputBits R) V) V :=
  let original := (Program.identity (seededCheckerboardInputBits P)).restrictInput
    (predicate := HasEvenCheckerboardLaw R)
  (fieldedCheckerboardDecodeProgram P (fieldedCheckerboardSiteScaleWriter P leftMenu rightMenu)
    normalizer C.scale faceScale faceScale).comp (original.mapFirst V)

end SymPlGH.Record
