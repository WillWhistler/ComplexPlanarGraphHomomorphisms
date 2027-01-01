module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import SymPlGH.Problem.BlackFace.BlackFaceFineSignedFactors
public import SymPlGH.Problem.BlackFace.BlackFaceScaledScalar

/-!
# The closed scalar of the native checkerboard query

After the original site colours are chosen, signed endpoints
are summed independently of the black faces. Their class reads
and the ordered face factors yield the public closed scalar.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.CheckerboardSiteCoupon
open scoped Classical BigOperators

variable {l r d : ℕ} {P : Presentation l r} {R : ResiduePalette P}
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
    (input : EvenCheckerboardInput R)

abbrev BlackFaceFineClosedScalar.graph := input.val.source.graph
open BlackFaceFineClosedScalar
private abbrev Neg := PublicNegativeEdge (graph input) input.val.success
private abbrev Face := CheckerboardNativeFace (graph input) input.val.seed
private abbrev width := checkerboardNativeFaceWidth (graph input) input.val.seed
private abbrev Choice := PublicBlockAssignment (graph input) l r
private abbrev SignedPins := ((Neg input → Fin l) × (Neg input → Fin r))
private abbrev State := CheckerboardNativeNamedColours input.val
abbrev BlackFaceFineClosedScalar.Wire := CheckerboardNativeWire (graph input) input.val.success

@[instance_reducible] def BlackFaceFineClosedScalar.wireFintype : Fintype (Wire input) := by
  change Fintype (({e : Fin (graph input).val.edges.length //
    computedPublicNegativeEdge (graph input) input.val.success e = true} × Bool) ⊕
    ({d : Fin (publicBlockFaceMap (graph input)).dartCount //
      computedCheckerboardBit (publicBlockFaceMap (graph input)) d = true} × Fin 2))
  infer_instance

attribute [local instance] wireFintype

variable (basis : Domain d ≃ Fin l × Fin l) (faceScale : P.field.K)
    (well : (publicBlockFaceMap (graph input)).WellFormed)
    (capRead : ∀ x y : Fin l, cap.tensor ![.inl x,.inl y] = faceScale * (if x = y then 1 else 0))
    (leftPrimal : ∀ x y : Fin l, leftRead.primal ⟨.inl x,rfl⟩ (.inl y) = if y = x then 1 else 0)
    (leftDual : ∀ x y : Fin l, leftRead.dual ⟨.inl x,rfl⟩ (.inl y) = if y = x then 1 else 0)

attribute [local irreducible] checkerboardNativeFineCoordinates publicCheckerboardBoundaryIndex
  numberedCheckerboardProgram publicExteriorRawShapeProgram MapCode.orbitPortList otherBlackFaceRoots

private abbrev chart := checkerboardNativeFineCoordinates input.val basis
private abbrev moment (sigma : Choice (l := l) (r := r) input) :=
  checkerboardPublicMoment input.val.source (checkerboardFineLeftPhase leftRead) (checkerboardFineRightPhase rightRead) sigma
private abbrev sites (sigma : Choice (l := l) (r := r) input) :=
  ∏ v, checkerboardFineSiteScalar leftRead rightRead input.val v * moment leftRead rightRead input sigma v
private abbrev arm (sigma : Choice (l := l) (r := r) input) (s : SignedPins (l := l) (r := r) input) :=
  ∏ e : Neg input,
    checkerboardFineLeftArm leftRead (checkerboardFineLeftEndColour input.val sigma e) (s.1 e) *
    checkerboardFineRightArm rightRead (s.2 e) (checkerboardFineRightEndColour input.val sigma e)
private abbrev signedTable (s : SignedPins (l := l) (r := r) input) :=
  ∏ e : Neg input, edge.table (fun _ => .inl (s.1 e)) (fun _ => .inr (s.2 e))
private abbrev leafTable (sigma : Choice (l := l) (r := r) input) :=
  checkerboardPlacedLeaf input.val.source input.val.success input.val.seed basis
    (checkerboardFinePrimal rightRead) (checkerboardFineDual rightRead) sigma
private abbrev faceLeaves (sigma : Choice (l := l) (r := r) input) (f : Face input)
    (word : Fin (width input f) → Domain d) :=
  ∏ j, leafTable rightRead input basis sigma
    (checkerboardFineFaceVisit (graph input) input.val.success input.val.seed f j) (word j)
private abbrev faceTrace (f : Face input) (word : Fin (width input f) → Domain d) :=
  faceScale ^ width input f * numberedFaceTrace basis word

private theorem sameEnumeration {A : Type} (one two : Fintype A) :
    @Finset.univ A one = @Finset.univ A two := by
  ext a
  exact iff_of_true (@Finset.mem_univ A one a) (@Finset.mem_univ A two a)

private def wireWeight (coords : CheckerboardFineRailColours (l := l) (r := r) (d := d) input.val) : P.field.K :=
  (∑ sigma : Choice (l := l) (r := r) input, sites leftRead rightRead input sigma *
    arm leftRead rightRead input sigma coords.1 * ∏ f, faceLeaves rightRead input basis sigma f (coords.2 f)) *
    (signedTable edge input coords.1 * ∏ f, faceTrace input basis faceScale f (coords.2 f))

variable (C : CheckerboardSignedClassRead leftRead rightRead edge)

end SymPlGH.Record
