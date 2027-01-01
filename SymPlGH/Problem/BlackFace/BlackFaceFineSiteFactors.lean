module

public import SymPlGH.Problem.BlackFace.BlackFaceFinePointWeights
public import SymPlGH.Problem.BlackFace.BlackFaceFineFaceFactors

/-!
# Group the incident factors by signed edge and black visit

The two arms of a signed edge retain their fine colours on
their own shores. The two leaf rails use the original visit to
read their shared matrix coordinate at the old site's colour.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.CheckerboardSiteCoupon
open scoped BigOperators Classical

variable {l r d : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {left_grade right_grade leaf : R.PortCurrent}
    {left : CheckerboardSiteCouponMenu R false false left_grade leaf}
    {right : CheckerboardSiteCouponMenu R true false right_grade leaf}
    (leftRead : FineSiteRead left) (rightRead : FineSiteRead right)
    (input : SeededCheckerboardInput P)

abbrev BlackFaceFineSiteFactors.graph := input.source.graph
open BlackFaceFineSiteFactors
private abbrev Site := PublicExteriorSite (graph input)
abbrev Neg_blackFaceFineSiteFactors := PublicNegativeEdge (graph input) input.success
private abbrev Face := CheckerboardNativeFace (graph input) input.seed
private abbrev width := checkerboardNativeFaceWidth (graph input) input.seed
abbrev BlackFaceFineSiteFactors.Choice := PublicBlockAssignment (graph input) l r
abbrev BlackFaceFineSiteFactors.valid := Classical.choose (graph input).property

attribute [local irreducible] checkerboardNativeFineCoordinates publicCheckerboardBoundaryIndex
  numberedCheckerboardProgram publicExteriorRawShapeProgram MapCode.orbitPortList otherBlackFaceRoots

variable (sigma : Choice input)

/-- The original left colour at the endpoint of this signed occurrence. -/
def checkerboardFineLeftEndColour (e : Neg_blackFaceFineSiteFactors input) : Fin l :=
  sigma.1 ⟨(((graph input).val.edges.get e.val).1),(valid input e.val).1⟩

/-- The original right colour at the endpoint of this signed occurrence. -/
def checkerboardFineRightEndColour (e : Neg_blackFaceFineSiteFactors input) : Fin r :=
  sigma.2 ⟨(((graph input).val.edges.get e.val).2),(valid input e.val).2⟩

variable (basis : Domain d ≃ Fin l × Fin l) (state : CheckerboardNativeNamedColours input)
private abbrev coordinates := checkerboardNativeFineCoordinates input basis state

variable
    (leftPrimal : ∀ x y : Fin l, leftRead.primal ⟨.inl x,rfl⟩ (.inl y) = if y = x then 1 else 0)
    (leftDual : ∀ x y : Fin l, leftRead.dual ⟨.inl x,rfl⟩ (.inl y) = if y = x then 1 else 0)

end SymPlGH.Record
