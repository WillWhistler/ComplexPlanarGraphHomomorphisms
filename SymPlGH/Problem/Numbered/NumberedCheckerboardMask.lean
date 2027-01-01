module

public import SymPlGH.Problem.Numbered.NumberedCheckerboardPortOrder
public import SymPlGH.Source.Map.MapModTwoPlanarFacePotential
public import SymPlGH.Core.Finite.FiniteBooleanFourthDifferenceDotSign
public import SymPlGH.Source.ShapeOddBoundaryComponentTag

/-!
# Select the all-even components of the computed plane map

The physical dart map inherits its original vertex's component tag.
Its rotation and edge pairing are unchanged. The selected component
checkerboard has the usual edge flip precisely where the tag is true.
-/

@[expose] public section

noncomputable section

namespace PlanarCounting.Statement.GraphCode

open SymPlGH.Source
open SymPlGH.Medial
open PlanarHom.MultiGraph.IncidenceOrdering
open scoped Classical

variable (g : GraphCode) (valid : g.Valid)

abbrev NumberedCheckerboardMask.mixed := g.toPlanarHomMixedCode
open NumberedCheckerboardMask
abbrev NumberedCheckerboardMask.mixedValid := g.toPlanarHomMixedCode_valid valid
abbrev ordering := g.publicComputedOrdering valid

/-- The even-component tag on a numbered map dart. -/
def computedMapAllEven (d : Fin (g.computedMap valid).dartCount) : Bool :=
  (ordering g valid).allEvenComponentAt
    (computedRotationDartHost (mixed g) (mixedValid g valid) d)

/-- The all-even bit of the computed map at an original dart is the all-even component bit at the
    dart's vertex. -/
@[simp] theorem computedMapAllEven_original (d : Fin g.edges.length × Bool) :
    g.computedMapAllEven valid (g.originalDartToComputedMap valid d) =
      (ordering g valid).allEvenComponentAt ((toPlanarHomGraph (g.toGraph valid)).dartVertex d) :=
  congrArg (ordering g valid).allEvenComponentAt (g.originalDartToComputedMap_host valid d)

/-- The all-even flag of a port is the flag of its component. -/
@[simp] theorem computedMapAllEven_port (x : Fin g.vertices)
    (i : Fin ((ordering g valid).degree x)) :
    g.computedMapAllEven valid (g.computedMapPort valid x i) = (ordering g valid).allEvenComponentAt x :=
  congrArg (ordering g valid).allEvenComponentAt (g.computedMapPort_host valid x i)

/-- The all-even flag is invariant under rotation. -/
@[simp] theorem computedMapAllEven_rotation (d : Fin (2 * g.toPlanarHomMixedCode.edges.length)) :
    g.computedMapAllEven valid ((g.computedMap valid).rotation d) = g.computedMapAllEven valid d := by
  simp only [computedMapAllEven,GraphCode.computedMap,mixed,computedRotationDartHost_rotation]

/-- The all-even flag is invariant under pairing. -/
@[simp] theorem computedMapAllEven_pairing (d : Fin (g.computedMap valid).dartCount) :
    g.computedMapAllEven valid ((g.computedMap valid).pairing d) = g.computedMapAllEven valid d := by
  obtain ⟨dart,rfl⟩ := (g.originalDartToComputedMap valid).surjective d
  rw [g.originalDartToComputedMap_pairing,g.computedMapAllEven_original,g.computedMapAllEven_original]
  exact (ordering g valid).allEvenComponentAt_flip dart

end PlanarCounting.Statement.GraphCode
