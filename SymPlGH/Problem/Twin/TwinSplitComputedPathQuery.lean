module

public import SymPlGH.Problem.Public.PublicMixedIncidence
public import SymPlGH.Problem.Twin.TwinSplitNumberedGraph

/-!
# Twin-splitting query from the computed public incidence order

The source-paid active-input writer and computed-row machine determine one
specific incidence ordering. A drawing of its Fisher path core lets the
rooted-package construction produce a plane numbered query. The
labelled-value identity then uses that same computed ordering.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity

/-- The geometric resource required for the particular order emitted by
the public row machine. -/
def PublicComputedActivePathCorePlane (input : PlaneGraphInput) : Prop :=
  (PlanarHom.Fisher.pathCoreGraph
    ((publicPrintedActivePlaneInputProgram.run input).val.publicComputedOrdering
      (Classical.choose
        (publicPrintedActivePlaneInputProgram.run input).property))).Planar

/-- A drawing of the computed Fisher path core gives a drawing of the
physical twin-splitting base with the same endpoint order. -/
theorem publicComputedActiveBase_plane
    (input : PlaneGraphInput)
    (hpath : PublicComputedActivePathCorePlane input) :
    (twinBaseGraph (publicComputedActivePathOrdering input)).IsPlane := by
  exact twinBaseGraph_plane_of_fisher
    (publicPrintedActivePlaneInputProgram_noIsolates input)
    ((publicPrintedActivePlaneInputProgram.run input).val.publicComputedOrdering
      (Classical.choose
        (publicPrintedActivePlaneInputProgram.run input).property))
    (fromPlanarHomGraph_isPlane hpath)

/-- All rooted moment packages can be attached to the computed path base
without changing its incidence order or losing planarity. -/
theorem publicComputedActiveExpanded_plane
    (input : PlaneGraphInput) (package : TwinMomentPackage)
    (hpath : PublicComputedActivePathCorePlane input) :
    (twinExpandedGraph package
      (publicComputedActivePathOrdering input)).IsPlane :=
  twinExpandedGraph_plane_of_base
    (publicComputedActivePathOrdering input) package
    (publicComputedActiveBase_plane input hpath)

/-- Number the computed physical expansion as a public plane input. -/
def publicComputedActiveExpandedInput
    (input : PlaneGraphInput) (package : TwinMomentPackage)
    (hpath : PublicComputedActivePathCorePlane input) :
    PlaneGraphInput :=
  twinExpandedPlaneInput package
    (publicComputedActivePathOrdering input)
    (publicComputedActiveExpanded_plane input package hpath)

/-- The expanded input has the twin expanded graph code. -/
@[simp] theorem publicComputedActiveExpandedInput_code
    (input : PlaneGraphInput) (package : TwinMomentPackage)
    (hpath : PublicComputedActivePathCorePlane input) :
    (publicComputedActiveExpandedInput input package hpath).val =
      twinExpandedGraphCode package
        (publicComputedActivePathOrdering input) := rfl

end SymPlGH.GHStatement
