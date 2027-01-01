module

public import SymPlGH.Problem.ComputedRotationComponents
public import SymPlGH.Problem.Numbered.NumberedGraphContour
public import SymPlGH.Problem.ComputedRotationMap
public import SymPlGH.Bridge.RotationContourEulerSystem
public import PlanarHom.RotationRowsEulerTransport

/-!
# A plane rotation system of every planar multigraph

Every finite multigraph with a crossing-free plane drawing has rotation
rows whose two-permutation map has Euler measure zero (genus zero on every
component; loops, parallel edges and isolated vertices are allowed).

The rows are those computed by the LR planarity test on the numbered code
of the graph (`contourCode`), transported back along the numbering. The
planarity of the computed map is `computedRotationMap_isPlanar`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.Complexity
open SymPlGH.Source SymPlGH.Bridge.RotationContour SymPlGH.Medial
open PlanarHom.RadialPotts.Assembly PlanarHom.PlanarityLRConstraints

set_option maxHeartbeats 600000 in
/-- The computed rows of a planar mixed code have Euler measure zero. -/
theorem computedRows_planarEulerMeasure (g : MixedCode) {bt ut : ℕ} (hp : g.PlanarValid bt ut) :
    (rotationSystem (directRotationRows g hp.1 (decideAligned g).2)).planarEulerMeasure = 0 := by
  let map := computedRotationMap g hp.1
  let well : map.WellFormed := computedRotationMap_wellFormed g hp.1
  let compare : (rotationSystem (directRotationRows g hp.1 (decideAligned g).2)).Isomorphism
      (map.componentPermutationSystem well) :=
    { pointEquiv := dartIndexEquiv g.edges.length
      left_commutes := fun a => (computedRotationMap_rotation_apply g hp.1 a).symm
      right_commutes := fun a => (computedRotationMap_pairing_apply g hp.1 a).symm }
  exact compare.planarEulerMeasure_eq.trans
    (map.componentPermutationSystem_planarEulerMeasure_zero well
      (computedRotationMap_isPlanar g hp))

/-- Transported rows have an isomorphic rotation system. -/
def transportRotationSystemIso {V E W F : Type} [Fintype V] [Fintype E] [Fintype W] [Fintype F]
    [DecidableEq (Dart E)] [DecidableEq (Dart F)] {G : MultiGraph V E} {H : MultiGraph W F}
    (R : RotationRows G) (i : IncidenceEquiv G H) :
    (rotationSystem R).Isomorphism (rotationSystem (R.transport i)) where
  pointEquiv := i.darts
  left_commutes a := (RotationRows.transport_rotation_step R i a).symm
  right_commutes a := by
    obtain ⟨e, b⟩ := a
    cases b <;> rfl

/-- **A plane rotation system of a planar multigraph.** -/
theorem exists_planeRows {V E : Type} [Fintype V] [Fintype E] [DecidableEq (Dart E)]
    (G : MultiGraph V E) (plane : G.Planar) :
    ∃ R : RotationRows G, (rotationSystem R).planarEulerMeasure = 0 := by
  classical
  have hp := contourCode_plane G plane
  let i := contourCodeIncidence G
  let R0 := directRotationRows (contourCode G) hp.1 (decideAligned (contourCode G)).2
  refine ⟨R0.transport i.symm, ?_⟩
  rw [← (transportRotationSystemIso R0 i.symm).planarEulerMeasure_eq]
  exact computedRows_planarEulerMeasure (contourCode G) hp

end SymPlGH
