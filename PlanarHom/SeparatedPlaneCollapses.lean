module

public import PlanarHom.ProperPlaneCollapse

/-!
# Simultaneous collapse of separated plane supports

Each local collapse fixes every other support. Composing the local maps then
identifies precisely the points within one selected support. This applies to
disjoint drawn trees, including the star-and-port trees used in graph gadgets.
-/

@[expose] public section

noncomputable section
open Set
namespace PlanarHom.MultiGraph

variable {ι : Type*} [DecidableEq ι] (S : ι → Set Plane)

/-- The geometric quotient by a finite collection of disjoint supports. -/
structure SeparatedPlaneCollapse (active : Finset ι) where
  map : C(Plane, Plane)
  proper : IsProperMap map
  onto : Function.Surjective map
  fibers : ∀ x y, map x = map y ↔ x = y ∨
    ∃ i ∈ active, x ∈ S i ∧ y ∈ S i
  fixes_other : ∀ i ∉ active, ∀ x ∈ S i, map x = x

namespace SeparatedPlaneCollapse

variable {S} {active : Finset ι}

/-- The empty collapse is the identity map. -/
def empty : SeparatedPlaneCollapse S ∅ where
  map := ContinuousMap.id Plane
  proper := isProperMap_id
  onto := Function.surjective_id
  fibers := by simp
  fixes_other := by simp

omit [DecidableEq ι] in
/-- A previously collapsed family has no new preimages of a disjoint support. -/
theorem mem_support_iff (C : SeparatedPlaneCollapse S active)
    (hdis : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    {i : ι} (hi : i ∉ active) (x : Plane) :
    C.map x ∈ S i ↔ x ∈ S i := by
  constructor
  · intro hx
    have hfix := C.fixes_other i hi (C.map x) hx
    rcases (C.fibers x (C.map x)).mp hfix.symm with heq | ⟨j,hj,hxj,hyj⟩
    · exact heq ▸ hx
    · have hji : j ≠ i := by
        intro h
        exact hi (h ▸ hj)
      exact False.elim ((Set.disjoint_left.mp (hdis j i hji)) hyj hx)
  · intro hx
    rw [C.fixes_other i hi x hx]
    exact hx

/-- Adjoin a collapse whose map fixes all other supports. -/
def insert (C : SeparatedPlaneCollapse S active)
    (hdis : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (i : ι) (hi : i ∉ active)
    {c : Plane} (D : ProperPlaneCollapse (S i) c)
    (hD : ∀ j, j ≠ i → ∀ x ∈ S j, D.map x = x) :
    SeparatedPlaneCollapse S (insert i active) where
  map := D.map.comp C.map
  proper := D.proper.comp C.proper
  onto := D.onto.comp C.onto
  fibers := by
    intro x y
    change D.map (C.map x) = D.map (C.map y) ↔ _
    constructor
    · intro h
      rcases (D.fibers (C.map x) (C.map y)).mp h with hxy | ⟨hx,hy⟩
      · rcases (C.fibers x y).mp hxy with hxy | ⟨j,hj,hx,hy⟩
        · exact Or.inl hxy
        · exact Or.inr ⟨j,Finset.mem_insert_of_mem hj,hx,hy⟩
      · exact Or.inr ⟨i,Finset.mem_insert_self i active,
          (C.mem_support_iff hdis hi x).mp hx,
          (C.mem_support_iff hdis hi y).mp hy⟩
    · rintro (rfl | ⟨j,hj,hx,hy⟩)
      · rfl
      · rcases Finset.mem_insert.mp hj with hji | hjactive
        · subst j
          rw [C.fixes_other i hi x hx, C.fixes_other i hi y hy]
          exact (D.fibers x y).mpr (Or.inr ⟨hx,hy⟩)
        · exact congrArg D.map ((C.fibers x y).mpr
            (Or.inr ⟨j,hjactive,hx,hy⟩))
  fixes_other := by
    intro j hj x hx
    have hji : j ≠ i := by
      intro h
      exact hj (h ▸ Finset.mem_insert_self i active)
    have hjactive : j ∉ active := by
      intro h
      exact hj (Finset.mem_insert_of_mem h)
    change D.map (C.map x) = x
    rw [C.fixes_other j hjactive x hx, hD j hji x hx]

/-- Local collapses with pairwise fixed supports combine into one exact
simultaneous collapse, with no assumption on the number of components. -/
theorem exists_full [Fintype ι]
    (hdis : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hlocal : ∀ i, ∃ c : Plane, ∃ D : ProperPlaneCollapse (S i) c,
      ∀ j, j ≠ i → ∀ x ∈ S j, D.map x = x) :
    Nonempty (SeparatedPlaneCollapse S (Finset.univ : Finset ι)) := by
  classical
  have hpartial (a : Finset ι) : Nonempty (SeparatedPlaneCollapse S a) := by
    induction a using Finset.induction_on with
    | empty => exact ⟨empty⟩
    | @insert i a hi ih =>
        obtain ⟨C⟩ := ih
        obtain ⟨c,D,hD⟩ := hlocal i
        exact ⟨C.insert hdis i hi D hD⟩
  exact hpartial Finset.univ

end SeparatedPlaneCollapse
end PlanarHom.MultiGraph
