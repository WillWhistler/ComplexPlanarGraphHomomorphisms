module

public import SymPlGH.Source.Permutation.PermutationStarRim
public import SymPlGH.Bridge.RotationContourEulerSystem
public import PlanarHom.RotationRowsFromPermutation
public import PlanarHom.RotationRowsHereditaryEuler

/-!
# Realize simultaneous star rims on a plane multigraph

The star centres are independent. Edges between other vertices remain
in the map, and parallel spokes or a single spoke produce the prescribed
parallel chords or rim loop.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationContour

open Equiv PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization
open SymPlGH.Source SymPlGH.Source.Permutation
open scoped Classical

variable {V E : Type} {G : MultiGraph V E} [DecidableEq E]

/-- A choice of star centres with no edge between them. -/
structure StarCentres (G : MultiGraph V E) where
  selected : V → Prop
  independent (d : Dart E) : selected (G.dartPair d).1 → ¬ selected (G.dartPair (reversePerm E d)).1

namespace StarCentres

variable (C : StarCentres G)

/-- The darts on selected edges. -/
abbrev Spoke := {d : Dart E // C.selected (G.dartPair d).1}

variable [Fintype V] [Fintype E]

/-- The star rim of the selected edges in the rotation system. -/
abbrev rim (rows : RotationRows G) : StarRim (rotationSystem rows) where
  centre d := C.selected (G.dartPair d).1
  rotates d := by
    have same := Equiv.Perm.sameCycle_apply_right.mpr
      (Equiv.Perm.SameCycle.refl rows.rotation d)
    have host := (rows.sameCycle_iff_host d (rows.rotation d)).mp same
    change C.selected (G.dartPair (rows.rotation d)).1 ↔ C.selected (G.dartPair d).1
    rw [host]
  apart := C.independent
  pairTwice := by rintro ⟨e,b⟩; cases b <;> rfl

/-- The added edge at a spoke joins its distant end to the distant end
of the next spoke around the centre. -/
def graph (rows : RotationRows G) : MultiGraph V (E ⊕ C.Spoke) where
  src := Sum.elim G.src (fun a => (G.dartPair (reversePerm E a.val)).1)
  dst := Sum.elim G.dst (fun a => (G.dartPair (reversePerm E (rows.rotation a.val))).1)

private def index (rows : RotationRows G) : Dart (E ⊕ C.Spoke) ≃ (C.rim rows).Darts where
  toFun
    | (.inl e,b) => .inl (e,b)
    | (.inr a,true) => (C.rim rows).outgoing a
    | (.inr a,false) => (C.rim rows).incoming ((C.rim rows).activeTurn a)
  invFun
    | .inl (e,b) => (.inl e,b)
    | .inr (.inl a) => (.inr a,true)
    | .inr (.inr a) => (.inr ((C.rim rows).activeTurn.symm a),false)
  left_inv := by rintro ⟨(e | a), b⟩ <;> cases b <;> simp
  right_inv := by rintro (⟨e,b⟩ | (a | a)) <;> simp

private theorem index_pairing (rows : RotationRows G) (d : Dart (E ⊕ C.Spoke)) :
    C.index rows (reversePerm (E ⊕ C.Spoke) d) = (C.rim rows).pairing (C.index rows d) := by
  rcases d with ⟨(e | a), b⟩ <;> cases b <;> try rfl
  change (C.rim rows).outgoing a = (C.rim rows).outgoing ((C.rim rows).activeTurn.symm ((C.rim rows).activeTurn a))
  rw [symm_apply_apply]

private theorem host_read (rows : RotationRows G) (d : Dart (E ⊕ C.Spoke)) :
    ((C.graph rows).dartPair d).1 = (G.dartPair ((C.rim rows).originalDart (C.index rows d))).1 := by
  rcases d with ⟨(e | a), b⟩ <;> cases b <;> rfl

private def graphRotation (rows : RotationRows G) : Equiv.Perm (Dart (E ⊕ C.Spoke)) :=
  (C.index rows).symm.permCongr (C.rim rows).rotation

private theorem graphRotation_step (rows : RotationRows G) (d : Dart (E ⊕ C.Spoke)) :
    C.index rows (C.graphRotation rows d) = (C.rim rows).rotation (C.index rows d) :=
  (C.index rows).apply_symm_apply _

/-- A rotation with zero Euler measure remains planar after all selected
stars receive their rims. The input vertices and their old incidences
are retained verbatim. -/
theorem planar (rows : RotationRows G)
    (incident : ∀ v, ∃ d : Dart E, (G.dartPair d).1 = v)
    (zero : (rotationSystem rows).planarEulerMeasure = 0) :
    (C.graph rows).Planar := by
  have reads (a b : Dart (E ⊕ C.Spoke)) :
      (C.graphRotation rows).SameCycle a b ↔ ((C.graph rows).dartPair a).1 = ((C.graph rows).dartPair b).1 := by
    rw [PlanarHom.FinitePermutationCycles.sameCycle_iff_of_step _ _ (C.index rows) (C.graphRotation_step rows),
      (C.rim rows).rotation_sameCycle_iff,C.host_read,C.host_read]
    exact rows.sameCycle_iff_host _ _
  have still_incident (v : V) : ∃ a : Dart (E ⊕ C.Spoke), ((C.graph rows).dartPair a).1 = v := by
    obtain ⟨⟨e,b⟩,read⟩ := incident v
    exact ⟨(.inl e,b),by cases b <;> exact read⟩
  let expandedRows := RotationRows.ofHostPermutation (C.graphRotation rows) reads still_incident
  let changeNames : (rotationSystem expandedRows).Isomorphism (C.rim rows).expanded := {
    pointEquiv := C.index rows
    left_commutes := fun d => by
      change C.index rows (expandedRows.rotation d) = _
      rw [RotationRows.ofHostPermutation_rotation _ _ _,C.graphRotation_step]
      rfl
    right_commutes := C.index_pairing rows }
  apply planar_of_rotationMeasure_zero expandedRows
  rw [changeNames.planarEulerMeasure_eq,(C.rim rows).planarEulerMeasure,zero]

end StarCentres

end SymPlGH.Bridge.RotationContour
