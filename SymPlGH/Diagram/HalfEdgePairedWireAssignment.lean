module

public import SymPlGH.Diagram.HalfEdge
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Ring.Semiconj

/-!
# Numbered internal and exposed wires in a half-edge diagram

Each wire has two flags. An exposed wire has one named boundary
value; every internal wire is summed once. This comparison keeps
the actual pairing, boundary and ordered vertex slots.
-/

@[expose] public section

namespace SymPlGH.Diagram.HalfEdge

open scoped BigOperators

universe u
variable {K : Type u} {d : ℕ} {Boundary : Type} [Fintype Boundary] [DecidableEq Boundary]

/-- A complete numbering of actual pairs in which each exposed
wire has exactly its prescribed boundary name. -/
structure PairedWireNumbering (diagram : HalfEdge K d Boundary) (Wire : Type) where
  flags : diagram.Flag ≃ (Wire ⊕ Boundary) × Bool
  mate : ∀ f, flags (diagram.pairing f) = ((flags f).1,!(flags f).2)
  boundary : ∀ b, (flags (diagram.boundaryFlag b)).1 = .inr b

namespace PairedWireNumbering

variable {diagram : HalfEdge K d Boundary} {Wire : Type} (number : PairedWireNumbering diagram Wire)

/-- Assign each literal flag the value of its named wire. -/
def assignment (inside : Wire → Domain d) (boundary : Boundary → Domain d) : diagram.FlagAssignment :=
  fun f => (number.flags f).1.elim inside boundary

/-- The numbered assignment is compatible with the boundary. -/
theorem assignment_compatible (inside : Wire → Domain d) (boundary : Boundary → Domain d) :
    diagram.Compatible (number.assignment inside boundary) boundary := by
  constructor
  · intro f
    simp only [assignment,number.mate]
  · intro b
    simp only [assignment,number.boundary,Sum.elim_inr]

theorem flags_eq_of_name {pins : diagram.FlagAssignment} {boundary : Boundary → Domain d}
    (valid : diagram.Compatible pins boundary) (f g : diagram.Flag) (name : (number.flags f).1 = (number.flags g).1) :
    pins f = pins g := by
  by_cases endBit : (number.flags f).2 = (number.flags g).2
  · have equal := number.flags.injective (Prod.ext name endBit)
    rw [equal]
  · have flip : (!(number.flags f).2) = (number.flags g).2 := by
      cases left : (number.flags f).2 <;> cases right : (number.flags g).2 <;>
        simp_all
    have paired : diagram.pairing f = g := by
      apply number.flags.injective
      rw [number.mate]
      exact Prod.ext name flip
    exact (valid.1 f).symm.trans (congrArg pins paired)

/-- A compatible assignment is exactly one assignment of the
free wires, with the displayed boundary values fixed in advance. -/
def assignmentEquiv (boundary : Boundary → Domain d) :
    {pins : diagram.FlagAssignment // diagram.Compatible pins boundary} ≃ (Wire → Domain d) where
  toFun p := fun w => p.val (number.flags.symm (.inl w,false))
  invFun inside := ⟨number.assignment inside boundary,number.assignment_compatible inside boundary⟩
  left_inv p := by
    apply Subtype.ext
    funext f
    change (number.flags f).1.elim (fun w => p.val (number.flags.symm (.inl w,false))) boundary = p.val f
    rcases name : (number.flags f).1 with wire | port
    · change p.val (number.flags.symm (Sum.inl wire,false)) = p.val f
      apply number.flags_eq_of_name p.property
      simp only [Equiv.apply_symm_apply,name]
    · change boundary port = p.val f
      rw [← p.property.2 port]
      apply number.flags_eq_of_name p.property
      exact (number.boundary port).trans name.symm
  right_inv inside := by
    funext wire
    simp only [assignment,Equiv.apply_symm_apply,Sum.elim_inl]

variable [CommSemiring K] [Fintype Wire] [DecidableEq Wire]

end PairedWireNumbering
end SymPlGH.Diagram.HalfEdge
