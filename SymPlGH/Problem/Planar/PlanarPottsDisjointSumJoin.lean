module

public import SymPlGH.Source.Map.MapDisjointSumJoin
public import SymPlGH.Problem.Planar.PlanarPottsVertexCornerJoin

/-!
# Colouring law for attaching two plane maps at one vertex

Numbered disjoint union separates the colour tables.  The first
cross-component vertex join has factor one: it keeps exactly those two
proper colourings whose selected vertices agree in colour.  This is the
local accounting law needed when a standalone clause cell is attached
to an ambient plane map.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source
open scoped Classical

/-- Split a colour table on the numbered disjoint dart intervals. -/
def disjointSumColourEquiv (left right : MapCode) (β : Type*) :
    (Fin (left.dartCount + right.dartCount) → β) ≃
      (Fin left.dartCount → β) × (Fin right.dartCount → β) where
  toFun colour :=
    (fun dart => colour (finSumFinEquiv (Sum.inl dart)),
      fun dart => colour (finSumFinEquiv (Sum.inr dart)))
  invFun pair := fun dart =>
    (finSumFinEquiv.symm dart).elim pair.1 pair.2
  left_inv colour := by
    funext dart
    obtain ⟨point, rfl⟩ := finSumFinEquiv.surjective dart
    cases point <;> simp
  right_inv pair := by
    apply Prod.ext <;> funext dart <;> simp

/-- A pair of colourings reads the first on left darts. -/
@[simp] theorem disjointSumColourEquiv_symm_apply_left
    (left right : MapCode) (β : Type*)
    (pair : (Fin left.dartCount → β) × (Fin right.dartCount → β))
    (dart : Fin left.dartCount) :
    ((disjointSumColourEquiv left right β).symm pair)
        (finSumFinEquiv (Sum.inl dart)) = pair.1 dart := by
  simp [disjointSumColourEquiv]

/-- A pair of colourings reads the second on right darts. -/
@[simp] theorem disjointSumColourEquiv_symm_apply_right
    (left right : MapCode) (β : Type*)
    (pair : (Fin left.dartCount → β) × (Fin right.dartCount → β))
    (dart : Fin right.dartCount) :
    ((disjointSumColourEquiv left right β).symm pair)
        (finSumFinEquiv (Sum.inr dart)) = pair.2 dart := by
  simp [disjointSumColourEquiv]

/-- A disjoint map colouring is precisely a pair of old proper
colourings. No count factor appears at this stage. -/
theorem properThreeColouring_disjointSum_iff
    (left right : MapCode)
    (colour : Fin (left.dartCount + right.dartCount) → Fin 3) :
    ProperThreeColouring (left.disjointSum right) colour ↔
      ProperThreeColouring left
          (disjointSumColourEquiv left right (Fin 3) colour).1 ∧
        ProperThreeColouring right
          (disjointSumColourEquiv left right (Fin 3) colour).2 := by
  constructor
  · rintro ⟨hrotation, hpairing⟩
    constructor
    · constructor
      · intro dart
        change colour (finSumFinEquiv
          (Sum.inl (left.rotation dart))) =
            colour (finSumFinEquiv (Sum.inl dart))
        rw [← left.disjointSum_rotation_left right dart]
        exact hrotation _
      · intro dart
        change colour (finSumFinEquiv
          (Sum.inl (left.pairing dart))) ≠
            colour (finSumFinEquiv (Sum.inl dart))
        rw [← left.disjointSum_pairing_left right dart]
        exact hpairing _
    · constructor
      · intro dart
        change colour (finSumFinEquiv
          (Sum.inr (right.rotation dart))) =
            colour (finSumFinEquiv (Sum.inr dart))
        rw [← left.disjointSum_rotation_right right dart]
        exact hrotation _
      · intro dart
        change colour (finSumFinEquiv
          (Sum.inr (right.pairing dart))) ≠
            colour (finSumFinEquiv (Sum.inr dart))
        rw [← left.disjointSum_pairing_right right dart]
        exact hpairing _
  · rintro ⟨⟨hleftRotation, hleftPairing⟩,
      ⟨hrightRotation, hrightPairing⟩⟩
    constructor
    · intro dart
      obtain ⟨point, rfl⟩ := finSumFinEquiv.surjective dart
      cases point with
      | inl old =>
          rw [left.disjointSum_rotation_left right old]
          exact hleftRotation old
      | inr old =>
          rw [left.disjointSum_rotation_right right old]
          exact hrightRotation old
    · intro dart
      obtain ⟨point, rfl⟩ := finSumFinEquiv.surjective dart
      cases point with
      | inl old =>
          rw [left.disjointSum_pairing_left right old]
          exact hleftPairing old
      | inr old =>
          rw [left.disjointSum_pairing_right right old]
          exact hrightPairing old

/-- A first vertex join of two plane maps accepts exactly compatible
pairs of proper colourings, with multiplicity one. -/
theorem properThreeColouring_disjointSum_join_iff
    (left right : MapCode)
    (hleft : left.WellFormed) (hright : right.WellFormed)
    (first : Fin left.dartCount) (second : Fin right.dartCount)
    (colour : Fin (left.dartCount + right.dartCount) → Fin 3) :
    ProperThreeColouring
        ((left.disjointSum right).joinVertexCorners
          (finSumFinEquiv (Sum.inl first))
          (finSumFinEquiv (Sum.inr second))) colour ↔
      ProperThreeColouring left
          (disjointSumColourEquiv left right (Fin 3) colour).1 ∧
        ProperThreeColouring right
          (disjointSumColourEquiv left right (Fin 3) colour).2 ∧
        colour (finSumFinEquiv (Sum.inl first)) =
          colour (finSumFinEquiv (Sum.inr second)) := by
  rw [properThreeColouring_joinVertexCorners_iff
    (left.disjointSum right)
    (left.disjointSum_wellFormed right hleft hright)
    (finSumFinEquiv (Sum.inl first))
    (finSumFinEquiv (Sum.inr second))
    (left.disjointSum_not_sameVertex_left_right right
      hleft hright first second) colour,
    properThreeColouring_disjointSum_iff]
  tauto

/-- Certified first attachment of a second plane map at a displayed
vertex of the first. -/
def joinDisjointPlanarPottsInput
    (left right : PlanarPottsInput)
    (first : Fin left.val.dartCount)
    (second : Fin right.val.dartCount) :
    PlanarPottsInput :=
  ⟨(left.val.disjointSum right.val).joinVertexCorners
      (finSumFinEquiv (Sum.inl first))
      (finSumFinEquiv (Sum.inr second)),
    left.val.disjointSum_joinVertexCorners_isPlane right.val
      left.property right.property first second⟩

end SymPlGH.Problem
