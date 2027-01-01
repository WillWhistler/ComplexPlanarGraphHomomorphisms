module

public import SymPlGH.Problem.Finite.FiniteMultigraphOneEdgeStretch

/-!
# One subdivided edge relative to existing vertex components

An existing selected-edge graph induces a setoid on its vertices.
Adjoining a new middle vertex and selecting either, both, or neither
half of a two-edge path changes its quotient in four controlled ways.
This is the local statement needed to induct the one-edge series law
over arbitrary edge occurrences.
-/

@[expose] public section

namespace SymPlGH.Problem.EdgeOccurrenceGraph

variable {V : Type*}

/-- One original-edge path over a pre-existing equivalence relation
on original vertices. Background related pairs remain available at
the left shore; the two path halves are optional generators. -/
inductive RelativeOneEdgeStep (background : Setoid V)
    (source target : V) (head tail : Prop) :
    (V ⊕ Unit) → (V ⊕ Unit) → Prop
  | old {u v : V} (h : background u v) :
      RelativeOneEdgeStep background source target head tail
        (Sum.inl u) (Sum.inl v)
  | first (h : head) :
      RelativeOneEdgeStep background source target head tail
        (Sum.inl source) (Sum.inr ())
  | last (h : tail) :
      RelativeOneEdgeStep background source target head tail
        (Sum.inr ()) (Sum.inl target)

/-- The same one-path generators before taking the background
equivalence closure. This makes the quotient calculation applicable
directly to an existing selected-edge graph. -/
inductive RelativeOneEdgeRawStep (raw : V → V → Prop)
    (source target : V) (head tail : Prop) :
    (V ⊕ Unit) → (V ⊕ Unit) → Prop
  | old {u v : V} (h : raw u v) :
      RelativeOneEdgeRawStep raw source target head tail
        (Sum.inl u) (Sum.inl v)
  | first (h : head) :
      RelativeOneEdgeRawStep raw source target head tail
        (Sum.inl source) (Sum.inr ())
  | last (h : tail) :
      RelativeOneEdgeRawStep raw source target head tail
        (Sum.inr ()) (Sum.inl target)

/-- Background components after the complete new edge is added. -/
def backgroundPlusEdgeSetoid (background : Setoid V)
    (source target : V) : Setoid V :=
  Relation.EqvGen.setoid
    (fun u v => background u v ∨ (u = source ∧ v = target))

/-- Taking old-edge components first does not change the result of
adding one unsplit edge occurrence. -/
theorem backgroundPlusEdge_generated_iff
    (raw : V → V → Prop) (source target u v : V) :
    backgroundPlusEdgeSetoid (Relation.EqvGen.setoid raw)
      source target u v ↔
      (Relation.EqvGen.setoid
        (fun x y => raw x y ∨ (x = source ∧ y = target))) u v := by
  constructor
  · intro h
    induction h with
    | rel _ _ hstep =>
        rcases hstep with hOld | hNew
        · induction hOld with
          | rel x y hraw =>
              exact Relation.EqvGen.rel _ _ (Or.inl hraw)
          | refl => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ ih₁ ih₂ =>
              exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
        · exact Relation.EqvGen.rel _ _ (Or.inr hNew)
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ =>
        exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · intro h
    induction h with
    | rel _ _ hstep =>
        rcases hstep with hOld | hNew
        · exact Relation.EqvGen.rel _ _
            (Or.inl (Relation.EqvGen.rel _ _ hOld))
        · exact Relation.EqvGen.rel _ _ (Or.inr hNew)
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ =>
        exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

section Cardinal

variable [Fintype V]

/-- Cardinality of the quotient of a finite carrier by a setoid. -/
noncomputable def setoidComponentCount {X : Type*} [Fintype X]
    (relation : Setoid X) : ℕ := by
  classical
  exact Fintype.card (Quotient relation)

end Cardinal

end SymPlGH.Problem.EdgeOccurrenceGraph
