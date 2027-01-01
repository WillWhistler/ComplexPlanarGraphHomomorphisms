module

public import PlanarHom.PlanarityLRPlanarEuler
public import PlanarHom.IndexedRotationCertificate
public import SymPlGH.Source.Map.MapPermutations

/-!
# Numbered map of the computed LR rotation

The PlanarHom LR algorithm computes an exact typed permutation of the
two darts of every edge occurrence. This module transports that
permutation to our numbered `MapCode`, pairing opposite darts of the
same occurrence. Loops and parallel edges retain separate darts.

The construction takes the actual LR output bits, with no supplied
embedding or side assignment. The map's Euler characteristic is read
from the computed permutation orbits.
-/

@[expose] public section

namespace SymPlGH.Medial

open SymPlGH.Source
open PlanarHom.Complexity
open PlanarHom.PlanarityLRRealization
open PlanarHom.PlanarityLRConstraints
open PlanarHom.RadialPotts.Assembly
open scoped Classical

noncomputable section

/-- The typed LR rotation computed from the graph itself. -/
def computedRotation
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) :
    Equiv.Perm (PlanarHom.MultiGraph.Medial.Dart
      (Fin g.edges.length)) :=
  (directRotationRows g hg (decideAligned g).2).rotation

/-- Convert the computed typed rotation to a finite numeric map code. -/
def computedRotationMap
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) :
    MapCode where
  dartCount := 2 * g.edges.length
  rotation :=
    (dartIndexEquiv g.edges.length).permCongr
      (computedRotation g hg)
  pairing :=
    (dartIndexEquiv g.edges.length).permCongr
      (reversePerm (Fin g.edges.length))

/-- The computed rotation map has two darts per edge. -/
@[simp] theorem computedRotationMap_dartCount
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) :
    (computedRotationMap g hg).dartCount =
      2 * g.edges.length := rfl

/-- The numbered rotation is exactly the conjugate of the computed LR
permutation, with no post hoc choice of an embedding. -/
theorem computedRotationMap_rotation_apply
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (dart : PlanarHom.MultiGraph.Medial.Dart
      (Fin g.edges.length)) :
    (computedRotationMap g hg).rotation
        (dartIndexEquiv g.edges.length dart) =
      dartIndexEquiv g.edges.length
        (computedRotation g hg dart) := by
  simp [computedRotationMap]

/-- The numbered pairing reverses exactly one edge-occurrence dart. -/
theorem computedRotationMap_pairing_apply
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut)
    (dart : PlanarHom.MultiGraph.Medial.Dart
      (Fin g.edges.length)) :
    (computedRotationMap g hg).pairing
        (dartIndexEquiv g.edges.length dart) =
      dartIndexEquiv g.edges.length
        (reversePerm (Fin g.edges.length) dart) := by
  simp [computedRotationMap]

/-- The computed map is well formed for every valid graph code,
independently of whether the graph is planar. -/
theorem computedRotationMap_wellFormed
    (g : MixedCode) {bt ut : ℕ} (hg : g.Valid bt ut) :
    (computedRotationMap g hg).WellFormed := by
  let dartEquiv := dartIndexEquiv g.edges.length
  let rotationPerm :=
    dartEquiv.permCongr (computedRotation g hg)
  let pairingPerm :=
    dartEquiv.permCongr
      (reversePerm (Fin g.edges.length))
  change Function.Bijective rotationPerm ∧
    Function.Involutive pairingPerm ∧
      ∀ dart, pairingPerm dart ≠ dart
  constructor
  · exact rotationPerm.bijective
  constructor
  · intro dart
    obtain ⟨typedDart, rfl⟩ := dartEquiv.surjective dart
    rcases typedDart with ⟨edge, side⟩
    cases side <;>
      simp [pairingPerm, dartEquiv, reversePerm,
        Equiv.permCongr_apply]
  · intro dart hfixed
    obtain ⟨typedDart, rfl⟩ := dartEquiv.surjective dart
    have htyped :
        reversePerm (Fin g.edges.length) typedDart = typedDart :=
      dartEquiv.injective (by
        simpa [pairingPerm, Equiv.permCongr_apply] using hfixed)
    rcases typedDart with ⟨edge, side⟩
    cases side <;> simp [reversePerm] at htyped

end
end SymPlGH.Medial
