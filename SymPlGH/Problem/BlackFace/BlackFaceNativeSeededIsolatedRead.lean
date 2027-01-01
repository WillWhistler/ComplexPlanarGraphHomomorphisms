module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeSeededSiteRead
public import SymPlGH.Problem.Native.NativeSealedUnarySum

/-!
# Read the isolated sites of the printed checkerboard

A site with no incident arms has a closed marked point.
Its value is the sum of its original mark word over the
colours of its shore, with no extra scale.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.NativeOrderedRailPiece
open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {grade leaf : R.PortCurrent}
    (input : SeededCheckerboardInput P)
    (v : PublicExteriorSite input.source.graph)
    (legal : R.Law input.source)
    (pins : CheckerboardSiteRailSlot input.source.graph v → Fin l ⊕ Fin r)

abbrev graph_blackFaceNativeSeededIsolatedRead := input.source.graph
abbrev BlackFaceNativeSeededIsolatedRead.word := checkerboardOriginalMarkedWord P input v
open BlackFaceNativeSeededIsolatedRead

/-- The socket tensor of an isolated site is the sum of its shore word value over all colours. -/
theorem checkerboardNativeIsolatedSite_socketTensor
    (isolated : v.elim (graph_blackFaceNativeSeededIsolatedRead input).val.leftDegree (graph_blackFaceNativeSeededIsolatedRead input).val.rightDegree = 0) :
    (checkerboardNativeIsolatedSite R input legal v isolated).socketTensor pins =
      ∑ x : Colour l r (shoreSide v), shoreWordValue P (shoreSide v) (word input v) x := by
  unfold checkerboardNativeIsolatedSite
  rw [nameSockets_socketTensor,ResidueBoundaryGadget.sealNeutralBoundary_sum]
  apply Finset.sum_congr rfl
  intro x _
  exact ((PlacedUnaryField.ofWord R (shoreSide v) (word input v)).read x).trans (one_mul _)

variable (well : (publicBlockFaceMap (graph_blackFaceNativeSeededIsolatedRead input)).WellFormed)
    (D : CheckerboardSiteCouponMenu R (shoreSide v) false grade leaf)
    (perArm : shoreComponent R (shoreSide v) grade = -2)
    (even : Even (v.elim (graph_blackFaceNativeSeededIsolatedRead input).val.leftDegree (graph_blackFaceNativeSeededIsolatedRead input).val.rightDegree))

attribute [local irreducible] checkerboardNumberedExchangedSite
  numberedCheckerboardProgram publicExteriorRawShapeProgram MapCode.orbitPortList otherBlackFaceRoots

/-- The socket tensor of a nullary exchanged site is the sum of its shore word value over all
    colours. -/
theorem checkerboardNumberedExchangedSite_nullaryRead
    (empty : (checkerboardArmWord (checkerboardPrintedSiteRow (graph_blackFaceNativeSeededIsolatedRead input) v)).length = 0) :
    (checkerboardNumberedExchangedSite input well v D perArm legal even).socketTensor pins =
      ∑ x : Colour l r (shoreSide v), shoreWordValue P (shoreSide v) (word input v) x := by
  unfold checkerboardNumberedExchangedSite
  rw [dite_eq_left empty]
  exact checkerboardNativeIsolatedSite_socketTensor input v legal pins _

variable (T : CheckerboardSiteCoupon.FineSiteRead D)

/-- Read the original fine colours for either a literal isolated
point or a positive-degree site at its printed arm count. -/
def checkerboardPrintedFineSiteValue : P.field.K :=
  let arms := (checkerboardArmWord (checkerboardPrintedSiteRow (graph_blackFaceNativeSeededIsolatedRead input) v)).length
  if arms = 0 then ∑ x : Colour l r (shoreSide v), shoreWordValue P (shoreSide v) (word input v) x
  else checkerboardFineSiteValue input v D pins T (arms-1)

/-- The socket tensor of the numbered exchanged site at `pins` is the printed fine site value at
    `pins`. -/
theorem checkerboardNumberedExchangedSite_printedFineRead :
    (checkerboardNumberedExchangedSite input well v D perArm legal even).socketTensor pins =
      checkerboardPrintedFineSiteValue input v pins D T := by
  let arms := (checkerboardArmWord (checkerboardPrintedSiteRow (graph_blackFaceNativeSeededIsolatedRead input) v)).length
  unfold checkerboardPrintedFineSiteValue
  by_cases empty : arms = 0
  · rw [ite_eq_left empty]
    exact checkerboardNumberedExchangedSite_nullaryRead input v legal pins well D perArm even empty
  · rw [ite_eq_right empty]
    exact checkerboardNumberedExchangedSite_fineRead input well v D perArm legal even pins T (arms-1)
      (Nat.sub_add_cancel (Nat.pos_of_ne_zero empty)).symm

end SymPlGH.Record
