module

public import SymPlGH.Problem.Public.PublicComputedCheckerboard
public import SymPlGH.Problem.Public.PublicMixedIncidence
public import SymPlGH.Source.Checkerboard.CheckerboardPortPairing

/-!
# The computed face map on the original ordered ports

The incidence endpoint bit and the outward face-dart bit are
opposites. The difference changes only the flag's name. The next
position in the original printed row is the computed map rotation.
-/

@[expose] public section

noncomputable section

namespace PlanarCounting.Statement.GraphCode

open SymPlGH.Source
open PlanarHom.MultiGraph.IncidenceOrdering
open PlanarHom.PlanarityLRRealization
open PlanarHom.RadialPotts.Assembly
open SymPlGH.Medial

variable (g : GraphCode) (valid : g.Valid)

abbrev NumberedCheckerboardPortOrder.mixed := g.toPlanarHomMixedCode
open NumberedCheckerboardPortOrder
abbrev NumberedCheckerboardPortOrder.good := g.toPlanarHomMixedCode_valid valid

/-- The literal old edge occurrence with the outward dart convention. -/
def originalDartToComputedMap : (Fin g.edges.length × Bool) ≃ Fin (g.computedMap valid).dartCount :=
  (((g.publicMixedIncidenceEquiv valid).darts).trans (reversePerm (Fin (mixed g).edges.length))).trans
    (dartIndexEquiv (mixed g).edges.length)

/-- The computed map pairs the image of a dart with the image of its reverse. -/
theorem originalDartToComputedMap_pairing (d : Fin g.edges.length × Bool) :
    (g.computedMap valid).pairing (g.originalDartToComputedMap valid d) =
      g.originalDartToComputedMap valid (d.1,!d.2) := by
  change (computedRotationMap (mixed g) (good g valid)).pairing
    (dartIndexEquiv _ (reversePerm _ ((g.publicMixedIncidenceEquiv valid).darts d))) = _
  rw [computedRotationMap_pairing_apply]
  rcases d with ⟨e,b⟩
  cases b <;> rfl

/-- The image of an original dart in the computed map is hosted at the dart's vertex. -/
theorem originalDartToComputedMap_host (d : Fin g.edges.length × Bool) :
    computedRotationDartHost (mixed g) (good g valid) (g.originalDartToComputedMap valid d) =
      (toPlanarHomGraph (g.toGraph valid)).dartVertex d := by
  let transfer := g.publicMixedIncidenceEquiv valid
  change (((mixed g).toMultiGraph (good g valid)).dartPair
    ((dartIndexEquiv _).symm (dartIndexEquiv _ (reversePerm _ (transfer.darts d))))).1 = _
  rw [Equiv.symm_apply_apply, ← PlanarHom.dartVertex_reverse]
  have read := transfer.dartVertex_eq d
  change ((mixed g).toMultiGraph (good g valid)).dartVertex (transfer.darts d) =
    (toPlanarHomGraph (g.toGraph valid)).dartVertex d at read
  simpa only [reversePerm,Equiv.coe_fn_mk,Bool.not_not,Prod.mk.eta] using read

/-- The map dart of one literal slot in the public computed port order. -/
def computedMapPort (x : Fin g.vertices) (i : Fin ((g.publicComputedOrdering valid).degree x)) :
    Fin (g.computedMap valid).dartCount :=
  g.originalDartToComputedMap valid ((g.publicComputedOrdering valid).darts ⟨x,i⟩)

private abbrev sourceRows :=
  directRotationRows (mixed g) (good g valid) (PlanarHom.PlanarityLRConstraints.decideAligned (mixed g)).2

/-- Every computed map port at vertex `x` is hosted at `x`. -/
theorem computedMapPort_host (x : Fin g.vertices) (i : Fin ((g.publicComputedOrdering valid).degree x)) :
    computedRotationDartHost (mixed g) (good g valid) (g.computedMapPort valid x i) = x := by
  rw [computedMapPort,g.originalDartToComputedMap_host]
  exact (g.publicComputedOrdering valid).darts_vertex ⟨x,i⟩

end PlanarCounting.Statement.GraphCode
