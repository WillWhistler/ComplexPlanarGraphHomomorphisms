module

public import SymPlGH.Problem.BlackFace.BlackFaceFinePointWeights
public import SymPlGH.Problem.BlackFace.BlackFaceNativeRecovery

/-!
# Site scale programs for the physical checkerboard tables

The original mark word is evaluated in the coupon itself.
The scale program reads the root of the corresponding charge,
one factor for every split, and the common head scale.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Record.CheckerboardSiteCoupon
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
    {grade leaf : R.PortCurrent} {D : CheckerboardSiteCouponMenu R side false grade leaf}

/-- Pointwise laws for the two fixed costed scale readers. -/
structure CheckerboardFineScalePrograms (T : FineSiteRead D)
    (menu : CheckerboardLocalScaleMenu P.field.toValueCodecPresentation) : Prop where
  root : ∀ n word, menu.root.run (n+1,word) = T.rootScale n
  nullary : ∀ word, menu.root.run (0,word) = 1
  split : ∀ n, menu.split.run n = T.splitScale n
  head : menu.unitScale * menu.armScale = T.headScale

variable (leftMenu rightMenu : CheckerboardLocalScaleMenu P.field.toValueCodecPresentation)
    (input : SeededCheckerboardInput P) (v : PublicExteriorSite input.source.graph)
    {a : R.PortCurrent} {siteMenu : CheckerboardSiteCouponMenu R (shoreSide v) false a leaf}
    (T : FineSiteRead siteMenu)
    (reads : CheckerboardFineScalePrograms T (checkerboardSourceSiteMenu P leftMenu rightMenu input v))

variable {left_grade right_grade : R.PortCurrent}
    {left : CheckerboardSiteCouponMenu R false false left_grade leaf}
    {right : CheckerboardSiteCouponMenu R true false right_grade leaf}
    (leftRead : FineSiteRead left) (rightRead : FineSiteRead right)
    (leftScales : CheckerboardFineScalePrograms leftRead leftMenu)
    (rightScales : CheckerboardFineScalePrograms rightRead rightMenu)

end SymPlGH.Record
