module

public import SymPlGH.Problem.ComputedRotationEdgeEquiv
public import SymPlGH.Problem.Medial.MedialStrandLabelSum
public import SymPlGH.Algorithm.Pfaffian.FiniteGraphCutRank

/-!
# Graph cuts on the computed rotation map

The computed rotation preserves the input vertex at the root of each
dart. Pulling a vertex bit through this host map gives a rotation-
invariant dart potential. Its change across a paired edge is the
ordinary graph cut bit on the corresponding edge occurrence.
-/

@[expose] public section

namespace SymPlGH.Medial

open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open PlanarHom.Complexity
open PlanarHom.PlanarityLRRealization
open PlanarHom.PlanarityLRConstraints
open PlanarHom.MultiGraph
open PlanarHom.RadialPotts.Assembly
open scoped Classical

/-- The input vertex at the root of a computed-map dart. -/
def computedRotationDartHost
    (code : MixedCode) {bt ut : ℕ} (hvalid : code.Valid bt ut)
    (dart : Fin (2 * code.edges.length)) : Fin code.vertices :=
  ((code.toMultiGraph hvalid).dartPair
    ((dartIndexEquiv code.edges.length).symm dart)).1

/-- The dart of an edge with flag `false` in the computed rotation map is hosted at the edge's
    target. -/
@[simp] theorem computedRotationDartHost_first
    (code : MixedCode) {bt ut : ℕ} (hvalid : code.Valid bt ut)
    (edge : Fin code.edges.length) :
    computedRotationDartHost code hvalid
      (dartIndexEquiv code.edges.length (edge, false)) =
      (code.toMultiGraph hvalid).dst edge := by
  simp [computedRotationDartHost, dartPair]

/-- The dart of an edge with flag `true` in the computed rotation map is hosted at the edge's
    source. -/
@[simp] theorem computedRotationDartHost_second
    (code : MixedCode) {bt ut : ℕ} (hvalid : code.Valid bt ut)
    (edge : Fin code.edges.length) :
    computedRotationDartHost code hvalid
      (dartIndexEquiv code.edges.length (edge, true)) =
      (code.toMultiGraph hvalid).src edge := by
  simp [computedRotationDartHost, dartPair]

/-- One step of the computed vertex rotation stays at its input
vertex, including at a loop. -/
theorem computedRotationDartHost_rotation
    (code : MixedCode) {bt ut : ℕ} (hvalid : code.Valid bt ut)
    (dart : Fin (2 * code.edges.length)) :
    computedRotationDartHost code hvalid
      ((computedRotationMap code hvalid).rotation dart) =
      computedRotationDartHost code hvalid dart := by
  obtain ⟨typed, rfl⟩ :=
    (dartIndexEquiv code.edges.length).surjective dart
  simp only [computedRotationDartHost,
    computedRotationMap_rotation_apply,
    Equiv.symm_apply_apply]
  simp only [computedRotation]
  let rows : RotationRows (code.toMultiGraph hvalid) :=
    directRotationRows code hvalid (decideAligned code).2
  change ((code.toMultiGraph hvalid).dartPair
      (rows.rotation typed)).1 =
    ((code.toMultiGraph hvalid).dartPair typed).1
  exact rows.rotation_host typed

/-- Put one input edge bit on both darts of that occurrence. -/
def computedRotationEdgeBits
    (code : MixedCode) (bits : Fin code.edges.length → ZMod 2) :
    Fin (2 * code.edges.length) → ZMod 2 :=
  fun dart => bits ((dartIndexEquiv code.edges.length).symm dart).1

/-- The lifted edge bits give each dart the bit of its edge. -/
@[simp] theorem computedRotationEdgeBits_apply
    (code : MixedCode) (bits : Fin code.edges.length → ZMod 2)
    (edge : Fin code.edges.length) (side : Bool) :
    computedRotationEdgeBits code bits
      (dartIndexEquiv code.edges.length (edge, side)) =
      bits edge := by
  simp [computedRotationEdgeBits]

end SymPlGH.Medial
