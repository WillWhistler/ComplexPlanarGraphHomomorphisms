module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeSeededIsolatedRead
public import SymPlGH.Problem.BlackFace.BlackFaceNativeMarkedSiteRead

/-!
# Expand each printed site over its original colour

The old site has one fine colour. Its mark word contributes once,
and the moment exponent is exactly half its degree. The arm and
leaf products are empty at an isolated site.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.CheckerboardSiteCoupon
open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {grade leaf : R.PortCurrent}
    (input : SeededCheckerboardInput P)
    (v : PublicExteriorSite input.source.graph)
    (D : CheckerboardSiteCouponMenu R (shoreSide v) false grade leaf)
    (T : FineSiteRead D)

abbrev graph_blackFaceFineSiteExpansion := input.source.graph
abbrev degree_blackFaceFineSiteExpansion := v.elim (graph_blackFaceFineSiteExpansion input).val.leftDegree (graph_blackFaceFineSiteExpansion input).val.rightDegree
abbrev BlackFaceFineSiteExpansion.arms := (checkerboardArmWord (checkerboardPrintedSiteRow (graph_blackFaceFineSiteExpansion input) v)).length
open BlackFaceFineSiteExpansion

/-- The physical site factor depends only on the old site degree. -/
def checkerboardFinePrintedScale : P.field.K :=
  if arms input v = 0 then 1 else T.scale (arms input v-1)

/-- The marked moment and all incident rail reads for one original
site colour. The isolated case uses the same coefficient. -/
def checkerboardFineSiteCoefficient
    (pins : CheckerboardSiteRailSlot (graph_blackFaceFineSiteExpansion input) v → Fin l ⊕ Fin r)
    (x : Colour l r (shoreSide v)) : P.field.K :=
  checkerboardFinePrintedScale input v D T *
    (T.phase x^(degree_blackFaceFineSiteExpansion input v/2) *
      shoreWordValue P (shoreSide v) (checkerboardOriginalMarkedWord P input v) x) *
    ((∏ a : CheckerboardPrintedArms (graph_blackFaceFineSiteExpansion input) v, T.arm x (pins (.inl a))) *
      ∏ f : CheckerboardPrintedLeaves (graph_blackFaceFineSiteExpansion input) v,
        T.primal x (pins (.inr (f,0))) * T.dual x (pins (.inr (f,1))))

end SymPlGH.Record
