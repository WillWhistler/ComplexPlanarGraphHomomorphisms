module

public import SymPlGH.Algorithm.Pfaffian.FiniteGraphPathParity

/-!
# Finite labelled walks and graph components

The parity solver accepts edge walks as concrete certificates. This module
shows that such walks express exactly the connectedness relation used by
the incidence-image theorem. The constructions preserve edge
labels, including parallel edges and loops.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

universe u v
variable {V : Type u} {E : Type v}
variable {source target : E → V}

/-- Append two edge walks by traversing the second walk's edges. -/
def EdgeWalk.append {first middle last : V}
    (before : EdgeWalk source target first middle)
    (after : EdgeWalk source target middle last) :
    EdgeWalk source target first last :=
  match after with
  | .nil _ => before
  | .snoc previous row connects =>
      .snoc (before.append previous) row connects

/-- Reverse a walk, retaining its labelled edges. -/
def EdgeWalk.reverse :
    {first last : V} → EdgeWalk source target first last →
      EdgeWalk source target last first
  | _, _, .nil vertex => .nil vertex
  | _, _, .snoc previous row connects =>
      let reversedEdge : EdgeWalk source target _ _ :=
        .snoc (.nil _) row (connects.elim
          (fun h => Or.inr ⟨h.2, h.1⟩)
          (fun h => Or.inl ⟨h.2, h.1⟩))
      reversedEdge.append previous.reverse

/-- An explicit labelled walk induces the generated endpoint relation. -/
theorem EdgeWalk.eqvGen {first last : V}
    (walk : EdgeWalk source target first last) :
    Relation.EqvGen (EndpointStep source target) first last := by
  induction walk with
  | nil => exact Relation.EqvGen.refl _
  | @snoc middle final previous row connects ih =>
      apply Relation.EqvGen.trans _ _ _ ih
      rcases connects with h | h
      · exact Relation.EqvGen.rel _ _ ⟨row, h.1, h.2⟩
      · exact (Relation.EqvGen.rel _ _
          (show EndpointStep source target final middle from
            ⟨row, h.2, h.1⟩)).symm

end SymPlGH.Algorithm.Pfaffian
