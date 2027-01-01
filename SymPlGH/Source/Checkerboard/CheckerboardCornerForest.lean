module

public import SymPlGH.Source.Checkerboard.CheckerboardCornerIncidence
public import SymPlGH.Source.Checkerboard.CheckerboardDualOccurrenceForest
public import SymPlGH.Source.Checkerboard.CheckerboardForestContourOrbits

/-!
# The original forest contracted at the physical corners

The host-side track at each corner is a leaf at a fresh midpoint.
It is contracted with the host tree, leaving one named primal
track for each vertex–face incidence.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation PlanarHom PlanarHom.MultiGraph Relation Set

private theorem connected_restrict_side {V E : Type*} {s t : E → V} {A B : Set E}
    (side : V → Bool) (mark : Bool)
    (first : ∀ e ∈ A, side (s e) = mark ∧ side (t e) = mark)
    (other : ∀ e ∈ B, side (s e) = !mark ∧ side (t e) = !mark)
    {x y : V} (walk : NamedEdgeConnected s t (A ∪ B) x y) :
    side x = side y ∧ (side x = mark → NamedEdgeConnected s t A x y) := by
  induction walk with
  | rel x y step =>
    obtain ⟨e,here,rfl,rfl⟩ := step
    rcases here with inA | inB
    · exact ⟨(first e inA).1.trans (first e inA).2.symm,fun _ => .rel _ _ ⟨e,inA,rfl,rfl⟩⟩
    · exact ⟨(other e inB).1.trans (other e inB).2.symm,fun same => by
        have h := (other e inB).1.symm.trans same
        cases mark <;> contradiction⟩
  | refl x => exact ⟨rfl,fun _ => .refl x⟩
  | symm x y _ ih => exact ⟨ih.1.symm,fun start => .symm _ _ (ih.2 (ih.1.trans start))⟩
  | trans x y z _ _ firstStep rest =>
    exact ⟨firstStep.1.trans rest.1,fun start =>
      .trans _ y _ (firstStep.2 start) (rest.2 (firstStep.1.symm.trans start))⟩

private theorem namedEdgeForest_of_separated_sides {V E : Type*} {s t : E → V} {A B : Set E}
    (left : NamedEdgeForest s t A) (right : NamedEdgeForest s t B) (side : V → Bool)
    (first : ∀ e ∈ A, side (s e) = false ∧ side (t e) = false)
    (other : ∀ e ∈ B, side (s e) = true ∧ side (t e) = true) :
    NamedEdgeForest s t (A ∪ B) := by
  rintro e (inA | inB) walk
  · apply left e inA
    have reduced : NamedEdgeConnected s t ((A \ {e}) ∪ B) (s e) (t e) :=
      namedEdgeConnected_mono s t (a := (A ∪ B) \ {e}) (b := (A \ {e}) ∪ B)
        (fun _ h => h.1.elim (fun hA => Or.inl ⟨hA,h.2⟩) Or.inr) _ _ walk
    exact (connected_restrict_side (A := A \ {e}) (B := B) side false (fun a h => first a h.1) other
      reduced).2 (first e inA).1
  · apply right e inB
    have reduced : NamedEdgeConnected s t ((B \ {e}) ∪ A) (s e) (t e) :=
      namedEdgeConnected_mono s t (a := (A ∪ B) \ {e}) (b := (B \ {e}) ∪ A)
        (fun _ h => h.1.elim Or.inr (fun hB => Or.inl ⟨hB,h.2⟩)) _ _ walk
    exact (connected_restrict_side (A := B \ {e}) (B := A) side true (fun a h => other a h.1) first
      reduced).2 (other e inB).1

/-- Two forests on opposite sides of a vertex partition remain a
forest when their two sides are joined by one specified edge. -/
theorem namedEdgeForest_join_separated_sides {V E : Type*} {s t : E → V} {A B : Set E} {bridge : E}
    (left : NamedEdgeForest s t A) (right : NamedEdgeForest s t B) (side : V → Bool)
    (first : ∀ e ∈ A, side (s e) = false ∧ side (t e) = false)
    (other : ∀ e ∈ B, side (s e) = true ∧ side (t e) = true)
    (sourceSide : side (s bridge) = false) (targetSide : side (t bridge) = true) :
    NamedEdgeForest s t (insert bridge (A ∪ B)) := by
  refine namedEdgeForest_insert s t (namedEdgeForest_of_separated_sides left right side first other) ?_
  intro path
  have different := (connected_restrict_side side false first other path).1
  rw [sourceSide,targetSide] at different
  cases different

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
variable (colour : (current.componentPermutationSystem valid).CheckerboardColouring)

private abbrev G := source.checkerboardTrackGraph well

variable (read : source.CheckerboardForestRead well state current valid origin)

end SymPlGH.Source.MapCode
