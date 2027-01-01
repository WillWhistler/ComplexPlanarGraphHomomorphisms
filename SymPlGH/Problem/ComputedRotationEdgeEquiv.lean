module

public import SymPlGH.Problem.ComputedRotationMap
public import SymPlGH.Problem.Medial.MedialStrandFiberSum
public import SymPlGH.Source.Map.MapPhysicalEdgeRelation

/-!
# Physical edges of a computed rotation map

The computed map has two darts per input edge occurrence. Its pairing
reverses the Boolean dart side and preserves the occurrence index.
Thus its physical-edge orbits are explicitly equivalent to the input
edge occurrences, including loops and parallel edges.
-/

@[expose] public section

namespace SymPlGH.Medial

open SymPlGH.Source
open SymPlGH.Source.Permutation
open PlanarHom.Complexity
open PlanarHom.RadialPotts.Assembly
open scoped Classical

theorem computedRotationPairing_preserves_edge
    (code : MixedCode) {bt ut : ℕ} (hvalid : code.Valid bt ut)
    (dart : Fin (2 * code.edges.length)) :
    ((dartIndexEquiv code.edges.length).symm
      ((computedRotationMap code hvalid).pairing dart)).1 =
      ((dartIndexEquiv code.edges.length).symm dart).1 := by
  obtain ⟨typed, rfl⟩ :=
    (dartIndexEquiv code.edges.length).surjective dart
  rw [computedRotationMap_pairing_apply]
  rcases typed with ⟨edge, side⟩
  cases side <;>
    simp [PlanarHom.PlanarityLRRealization.reversePerm]

/-- Read the source edge-occurrence index from a physical-edge orbit
of the computed rotation map. -/
noncomputable def computedRotationSourceEdgeIndex
    (code : MixedCode) {bt ut : ℕ} (hvalid : code.Valid bt ut) :
    SourceEdge (computedRotationMap code hvalid)
      (computedRotationMap_wellFormed code hvalid) →
      Fin code.edges.length :=
  Quotient.lift
    (fun dart => ((dartIndexEquiv code.edges.length).symm dart).1)
    (by
      intro first second hsame
      have hphysical :
          (computedRotationMap code hvalid).SamePhysicalEdge
            first second :=
        ((computedRotationMap code hvalid).samePhysicalEdge_iff_pairingSameCycle
          (computedRotationMap_wellFormed code hvalid)
          first second).mpr hsame
      rcases hphysical with heq | hpair
      · rw [heq]
      · rw [hpair]
        exact computedRotationPairing_preserves_edge
          code hvalid second)

/-- The source edge index of the class of a dart is the edge of that dart. -/
@[simp] theorem computedRotationSourceEdgeIndex_mk
    (code : MixedCode) {bt ut : ℕ} (hvalid : code.Valid bt ut)
    (dart : Fin (2 * code.edges.length)) :
    computedRotationSourceEdgeIndex code hvalid
      (⟦dart⟧ : SourceEdge (computedRotationMap code hvalid)
        (computedRotationMap_wellFormed code hvalid)) =
      ((dartIndexEquiv code.edges.length).symm dart).1 := rfl

theorem computedRotationEdgeClass_side_eq
    (code : MixedCode) {bt ut : ℕ} (hvalid : code.Valid bt ut)
    (edge : Fin code.edges.length) (side : Bool) :
    (⟦dartIndexEquiv code.edges.length (edge, side)⟧ :
      SourceEdge (computedRotationMap code hvalid)
        (computedRotationMap_wellFormed code hvalid)) =
      ⟦dartIndexEquiv code.edges.length (edge, false)⟧ := by
  cases side with
  | false => rfl
  | true =>
      apply Quotient.sound
      apply ((computedRotationMap code hvalid).samePhysicalEdge_iff_pairingSameCycle
        (computedRotationMap_wellFormed code hvalid) _ _).mp
      right
      rw [computedRotationMap_pairing_apply]
      rfl

/-- The physical-edge orbits of the computed rotation map are exactly
the original edge occurrences. -/
noncomputable def computedRotationSourceEdgeEquiv
    (code : MixedCode) {bt ut : ℕ} (hvalid : code.Valid bt ut) :
    SourceEdge (computedRotationMap code hvalid)
      (computedRotationMap_wellFormed code hvalid) ≃
      Fin code.edges.length where
  toFun := computedRotationSourceEdgeIndex code hvalid
  invFun edge :=
    (⟦dartIndexEquiv code.edges.length (edge, false)⟧ :
      SourceEdge (computedRotationMap code hvalid)
        (computedRotationMap_wellFormed code hvalid))
  left_inv := by
    intro orbit
    refine Quotient.inductionOn orbit ?_
    intro dart
    change (⟦dartIndexEquiv code.edges.length
      (((dartIndexEquiv code.edges.length).symm dart).1, false)⟧ :
        SourceEdge (computedRotationMap code hvalid)
          (computedRotationMap_wellFormed code hvalid)) = ⟦dart⟧
    exact
      (computedRotationEdgeClass_side_eq code hvalid
        ((dartIndexEquiv code.edges.length).symm dart).1
        ((dartIndexEquiv code.edges.length).symm dart).2).symm.trans
      (congrArg
        (fun index : Fin (2 * code.edges.length) =>
          (⟦index⟧ : SourceEdge (computedRotationMap code hvalid)
            (computedRotationMap_wellFormed code hvalid)))
        ((dartIndexEquiv code.edges.length).apply_symm_apply dart))
  right_inv := by
    intro edge
    simp [computedRotationSourceEdgeIndex]

/-- The inverse source edge equivalence sends an edge to the class of its first dart. -/
@[simp] theorem computedRotationSourceEdgeEquiv_symm_apply
    (code : MixedCode) {bt ut : ℕ} (hvalid : code.Valid bt ut)
    (edge : Fin code.edges.length) :
    (computedRotationSourceEdgeEquiv code hvalid).symm edge =
      (⟦dartIndexEquiv code.edges.length (edge, false)⟧ :
        SourceEdge (computedRotationMap code hvalid)
          (computedRotationMap_wellFormed code hvalid)) := rfl

end SymPlGH.Medial
