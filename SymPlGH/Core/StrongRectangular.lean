module

public import Mathlib.Tactic

/-!
# Strong rectangularity of finite relations

A relation is strongly rectangular when, for every permutation and
every split of its coordinates into two blocks, row supports are equal
or disjoint. The equivalent three-corners implication is exposed for
use with primitive-positive relations and Mal'tsev operations.
-/

@[expose] public section

namespace SymPlGH

open scoped Classical

/-- Suffixes completing one front assignment into a tuple of a
relation, after an arbitrary coordinate ordering. -/
noncomputable def relationRowSupport
    {D : Type*} [Fintype D] {arity front suffix : ℕ}
    (relation : (Fin arity → D) → Prop)
    (order : Fin (front + suffix) ≃ Fin arity)
    (x : Fin front → D) : Finset (Fin suffix → D) :=
  Finset.univ.filter (fun u =>
    relation ((Fin.append x u) ∘ order.symm))

/-- All coordinate partitions of a relation have equal-or-disjoint
row supports. -/
def IsStronglyRectangular
    {D : Type*} [Fintype D] {arity : ℕ}
    (relation : (Fin arity → D) → Prop) : Prop :=
  ∀ (front suffix : ℕ)
      (order : Fin (front + suffix) ≃ Fin arity)
      (x y : Fin front → D),
    relationRowSupport relation order x =
        relationRowSupport relation order y ∨
      Disjoint (relationRowSupport relation order x)
        (relationRowSupport relation order y)

/-- Three present corners of a rectangle force its fourth corner. -/
theorem IsStronglyRectangular.fourth_corner
    {D : Type*} [Fintype D] {arity front suffix : ℕ}
    {relation : (Fin arity → D) → Prop}
    (hrect : IsStronglyRectangular relation)
    (order : Fin (front + suffix) ≃ Fin arity)
    (x y : Fin front → D)
    (u v : Fin suffix → D)
    (hxu : relation ((Fin.append x u) ∘ order.symm))
    (hxv : relation ((Fin.append x v) ∘ order.symm))
    (hyu : relation ((Fin.append y u) ∘ order.symm)) :
    relation ((Fin.append y v) ∘ order.symm) := by
  classical
  have hxuMem : u ∈ relationRowSupport relation order x := by
    simpa [relationRowSupport] using hxu
  have hxvMem : v ∈ relationRowSupport relation order x := by
    simpa [relationRowSupport] using hxv
  have hyuMem : u ∈ relationRowSupport relation order y := by
    simpa [relationRowSupport] using hyu
  rcases hrect front suffix order x y with heq | hdisjoint
  · have hyvMem : v ∈ relationRowSupport relation order y := by
      rw [← heq]
      exact hxvMem
    simpa [relationRowSupport] using hyvMem
  · exact False.elim
      ((Finset.disjoint_left.mp hdisjoint) hxuMem hyuMem)

end SymPlGH
