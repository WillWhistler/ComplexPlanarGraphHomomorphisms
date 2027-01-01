module

public import SymPlGH.Problem.ColumnCornerRotation
public import SymPlGH.Bridge.RotationContourEulerSystem
public import PlanarHom.RotationRowsFromPermutation
public import PlanarHom.RotationRowsHereditaryEuler

/-!
# Actual planarity of all row-corner chords

The graph of temporary chords has the same vertices as the source.
Each new edge joins the column neighbours of consecutive row incidences.
Realizing the enlarged rotation gives a plane graph on these literal
vertices and edges, including when the new edge is a loop.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ColumnCorners

open Equiv PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization
open SymPlGH.Source SymPlGH.Bridge
open scoped Classical

variable {L R E : Type}

/-- Source graph, oriented from its row vertices to its column vertices. -/
def sourceGraph (rowOf : E → L) (columnOf : E → R) : MultiGraph (L ⊕ R) E :=
  ⟨Sum.inl ∘ rowOf, Sum.inr ∘ columnOf⟩

/-- New chords are indexed by their starting row incidence. -/
def chordGraph (rowOf : E → L) (columnOf : E → R) (row : Equiv.Perm E) :
    MultiGraph (L ⊕ R) (E ⊕ E) where
  src := Sum.elim (Sum.inl ∘ rowOf) (Sum.inr ∘ columnOf)
  dst := Sum.elim (Sum.inr ∘ columnOf) (fun e => .inr (columnOf (row e)))

private def vertexShore : L ⊕ R → Bool := Sum.elim (fun _ => true) (fun _ => false)

private theorem vertexShore_dart (rowOf : E → L) (columnOf : E → R) (d : Dart E) :
    vertexShore ((sourceGraph rowOf columnOf).dartPair d).1 = d.2 := by
  rcases d with ⟨e, b⟩
  cases b <;> rfl

/-- A row rotation of the source never changes the incidence shore. -/
theorem rotation_preserves_shore [DecidableEq E] (rowOf : E → L) (columnOf : E → R)
    (rows : RotationRows (sourceGraph rowOf columnOf)) (d : Dart E) :
    (rows.rotation d).2 = d.2 := by
  simpa only [vertexShore_dart] using congrArg vertexShore (rows.rotation_host d)

/-- Restrict a dart permutation preserving both shores to one shore. -/
def shoreTurn (P : Equiv.Perm (Dart E)) (preserves : ∀ a, (P a).2 = a.2)
    (shore : Bool) : Equiv.Perm E where
  toFun e := (P (e, shore)).1
  invFun e := (P.symm (e, shore)).1
  left_inv e := by
    have atShore : ((P (e, shore)).1, shore) = P (e, shore) :=
      Prod.ext rfl (preserves (e, shore)).symm
    dsimp only
    rw [atShore, Equiv.symm_apply_apply]
  right_inv e := by
    have preservedOpposite := preserves (P.symm (e, shore))
    rw [Equiv.apply_symm_apply] at preservedOpposite
    have atShore : ((P.symm (e, shore)).1, shore) = P.symm (e, shore) :=
      Prod.ext rfl preservedOpposite
    dsimp only
    rw [atShore, Equiv.apply_symm_apply]

/-- The source rotation on the chosen shore from the supplied plane rows. -/
def sourceTurn [DecidableEq E] {rowOf : E → L} {columnOf : E → R}
    (rows : RotationRows (sourceGraph rowOf columnOf)) (shore : Bool) : Equiv.Perm E :=
  shoreTurn rows.rotation (rotation_preserves_shore rowOf columnOf rows) shore

private def oldIndex : Dart E ≃ E ⊕ E where
  toFun d := if d.2 then .inl d.1 else .inr d.1
  invFun := Sum.elim (fun e => (e, true)) (fun e => (e, false))
  left_inv := by rintro ⟨e, b⟩; cases b <;> rfl
  right_inv := by rintro (e | e) <;> rfl

private def chordIndex (row : Equiv.Perm E) : Dart (E ⊕ E) ≃ Darts E where
  toFun
    | (.inl e, b) => .inl (oldIndex (e, b))
    | (.inr e, true) => outgoing e
    | (.inr e, false) => incoming (row e)
  invFun
    | .inl (.inl e) => (.inl e, true)
    | .inl (.inr e) => (.inl e, false)
    | .inr (.inl e) => (.inr e, true)
    | .inr (.inr e) => (.inr (row.symm e), false)
  left_inv := by rintro ⟨(e | e), b⟩ <;> cases b <;> simp [oldIndex]
  right_inv := by rintro ((e | e) | (e | e)) <;> simp [oldIndex]

private def originalIso [DecidableEq E] {rowOf : E → L} {columnOf : E → R}
    (rows : RotationRows (sourceGraph rowOf columnOf)) :
    (RotationContour.rotationSystem rows).Isomorphism
      (original (sourceTurn rows true) (sourceTurn rows false)) where
  pointEquiv := oldIndex
  left_commutes := by
    rintro ⟨e, b⟩
    have shore := rotation_preserves_shore rowOf columnOf rows (e, b)
    change oldIndex (rows.rotation (e, b)) = _
    cases b
    · have step : rows.rotation (e, false) = (sourceTurn rows false e, false) := Prod.ext rfl shore
      rw [step]
      rfl
    · have step : rows.rotation (e, true) = (sourceTurn rows true e, true) := Prod.ext rfl shore
      rw [step]
      rfl
  right_commutes := by
    rintro ⟨e, b⟩
    cases b <;> rfl

private theorem chordIndex_pairing (row : Equiv.Perm E) (d : Dart (E ⊕ E)) :
    chordIndex row (reversePerm (E ⊕ E) d) = pairing row (chordIndex row d) := by
  rcases d with ⟨(e | e), b⟩ <;> cases b <;>
    simp [chordIndex, oldIndex, reversePerm, pairing]

private theorem host_read (rowOf : E → L) (columnOf : E → R) (row : Equiv.Perm E)
    (d : Dart (E ⊕ E)) :
    ((chordGraph rowOf columnOf row).dartPair d).1 =
      ((sourceGraph rowOf columnOf).dartPair (oldIndex.symm (oldIncidence (chordIndex row d)))).1 := by
  rcases d with ⟨(e | e), b⟩ <;> cases b <;> rfl

private def chordRotation (row column : Equiv.Perm E) : Equiv.Perm (Dart (E ⊕ E)) :=
  (chordIndex row).symm.permCongr (rotation row column)

private theorem chordRotation_step (row column : Equiv.Perm E) (d : Dart (E ⊕ E)) :
    chordIndex row (chordRotation row column d) = rotation row column (chordIndex row d) :=
  (chordIndex row).apply_symm_apply _

variable [Fintype L] [Fintype R] [Fintype E] [DecidableEq E]

private theorem chordRotation_cycles {rowOf : E → L} {columnOf : E → R}
    (rows : RotationRows (sourceGraph rowOf columnOf)) (a b : Dart (E ⊕ E)) :
    (chordRotation (sourceTurn rows true) (sourceTurn rows false)).SameCycle a b ↔
      ((chordGraph rowOf columnOf (sourceTurn rows true)).dartPair a).1 =
        ((chordGraph rowOf columnOf (sourceTurn rows true)).dartPair b).1 := by
  let r := sourceTurn rows true
  let c := sourceTurn rows false
  rw [PlanarHom.FinitePermutationCycles.sameCycle_iff_of_step _ _ (chordIndex r)
    (chordRotation_step r c)]
  change (expanded r c).left.SameCycle _ _ ↔ _
  rw [rotation_sameCycle_iff, host_read, host_read]
  let a' := oldIndex.symm (oldIncidence (chordIndex r a))
  let b' := oldIndex.symm (oldIncidence (chordIndex r b))
  have transported := PlanarHom.FinitePermutationCycles.sameCycle_iff_of_step rows.rotation
    (original r c).left oldIndex (originalIso rows).left_commutes a' b'
  rw [oldIndex.apply_symm_apply, oldIndex.apply_symm_apply] at transported
  exact transported.symm.trans (rows.sameCycle_iff_host a' b')

/-- A bipartite source rotation with zero Euler measure supports
simultaneous insertion of the actual corner chords. -/
theorem chordGraph_planar {rowOf : E → L} {columnOf : E → R}
    (rows : RotationRows (sourceGraph rowOf columnOf))
    (incident : ∀ v, ∃ a : Dart E, ((sourceGraph rowOf columnOf).dartPair a).1 = v)
    (zero : (RotationContour.rotationSystem rows).planarEulerMeasure = 0) :
    (chordGraph rowOf columnOf (sourceTurn rows true)).Planar := by
  let r := sourceTurn rows true
  let c := sourceTurn rows false
  have chordIncident (v : L ⊕ R) :
      ∃ a : Dart (E ⊕ E), ((chordGraph rowOf columnOf r).dartPair a).1 = v := by
    obtain ⟨⟨e, b⟩, he⟩ := incident v
    exact ⟨(.inl e, b), he⟩
  let newRows := RotationRows.ofHostPermutation (chordRotation r c)
    (chordRotation_cycles rows) chordIncident
  have rotationRead : newRows.rotation = chordRotation r c := by
    exact RotationRows.ofHostPermutation_rotation _ _ _
  let iso : (RotationContour.rotationSystem newRows).Isomorphism (expanded r c) := {
    pointEquiv := chordIndex r
    left_commutes := fun d => by
      change chordIndex r (newRows.rotation d) = rotation r c (chordIndex r d)
      rw [rotationRead, chordRotation_step]
    right_commutes := chordIndex_pairing r }
  apply RotationContour.planar_of_rotationMeasure_zero newRows
  calc
    _ = (expanded r c).planarEulerMeasure := iso.planarEulerMeasure_eq
    _ = (original r c).planarEulerMeasure := planarEulerMeasure r c
    _ = _ := (originalIso rows).planarEulerMeasure_eq.symm.trans zero

end SymPlGH.TwoSorted.ColumnCorners
