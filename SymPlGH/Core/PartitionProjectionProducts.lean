module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Setoid.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Order.GaloisConnection.Basic
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Products of commuting equality tests

Commuting idempotent pair tests with the transitivity law give a
projection for each equality partition. The product of two such
projections enforces the join of their partitions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Classical

variable {I A : Type*} [Fintype I] [CommMonoid A]

/-- Compose all pair tests requested by the partition. -/
def partitionProjection (E : I → I → A) (p : Setoid I) : A :=
  ∏ ij ∈ Finset.univ.filter (fun ij : I × I => p ij.1 ij.2), E ij.1 ij.2

omit [Fintype I] in
private theorem absorb_prod (E : I → I → A) (X : A) (s : Finset (I × I))
    (absorb : ∀ ij ∈ s, X * E ij.1 ij.2 = X) :
    X * ∏ ij ∈ s, E ij.1 ij.2 = X := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert ij s hnotMem ih =>
    rw [Finset.prod_insert hnotMem, ← mul_assoc, absorb ij (Finset.mem_insert_self _ _)]
    exact ih (fun uv huv => absorb uv (Finset.mem_insert_of_mem huv))

omit [Fintype I] in
private theorem absorb_test {E : I → I → A}
    (idem : ∀ i j, E i j * E i j = E i j) {support : Finset (I × I)}
    {i j : I} (mem : (i, j) ∈ support) :
    (∏ ij ∈ support, E ij.1 ij.2) * E i j = ∏ ij ∈ support, E ij.1 ij.2 := by
  classical
  rw [← Finset.mul_prod_erase _ _ mem, mul_comm (E i j), mul_assoc, idem]

private theorem partitionProjection_absorb {E : I → I → A}
    (idem : ∀ i j, E i j * E i j = E i j) {p : Setoid I} {i j : I} (h : p i j) :
    partitionProjection E p * E i j = partitionProjection E p :=
  absorb_test idem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

omit [Fintype I] in
private theorem absorb_equivalenceClosure {E : I → I → A} {r : I → I → Prop}
    (refl : ∀ i, E i i = 1) (symm : ∀ i j, E i j = E j i)
    (trans : ∀ i j k, (E i j * E j k) * E i k = E i j * E j k)
    {X : A} (base : ∀ i j, r i j → X * E i j = X)
    {i j : I} (h : Relation.EqvGen r i j) : X * E i j = X := by
  induction h with
  | rel a b h => exact base a b h
  | refl i => rw [refl i, mul_one]
  | symm i j _ h => rw [symm j i, h]
  | trans i j k _ _ hab hbc =>
    have absorbTwo : X * (E i j * E j k) = X := by rw [← mul_assoc, hab, hbc]
    calc
      X * E i k = (X * (E i j * E j k)) * E i k := by rw [absorbTwo]
      _ = X := by rw [mul_assoc, trans i j k, absorbTwo]

/-- A generating list of equalities suffices to build the projection
for its full partition. For example, within a grouped class only
the comparisons of consecutive positions are needed. -/
theorem partitionProjection_eq_prod_generators (E : I → I → A)
    (refl : ∀ i, E i i = 1) (symm : ∀ i j, E i j = E j i)
    (idem : ∀ i j, E i j * E i j = E i j)
    (trans : ∀ i j k, (E i j * E j k) * E i k = E i j * E j k)
    (r : I → I → Prop) :
    partitionProjection E (Relation.EqvGen.setoid r) =
      ∏ ij ∈ Finset.univ.filter (fun ij : I × I => r ij.1 ij.2), E ij.1 ij.2 := by
  classical
  let p := Relation.EqvGen.setoid r
  let support := Finset.univ.filter (fun ij : I × I => r ij.1 ij.2)
  let X := ∏ ij ∈ support, E ij.1 ij.2
  have left : partitionProjection E p * X = partitionProjection E p :=
    absorb_prod E _ _ fun ij h => partitionProjection_absorb idem
      (Relation.EqvGen.rel _ _ (Finset.mem_filter.mp h).2)
  have right : X * partitionProjection E p = X :=
    absorb_prod E X _ fun ij h => absorb_equivalenceClosure refl symm trans
      (fun i j hr => absorb_test idem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩))
      (Finset.mem_filter.mp h).2
  change partitionProjection E p = X
  rw [← right, mul_comm X, left]

/-- The projection formula uses the equivalence closure of the combined
equality tests. Transitivity is the only extra relation beyond
idempotence, commutativity, symmetry and the reflexive test. -/
theorem partitionProjection_mul (E : I → I → A)
    (refl : ∀ i, E i i = 1) (symm : ∀ i j, E i j = E j i)
    (idem : ∀ i j, E i j * E i j = E i j)
    (trans : ∀ i j k, (E i j * E j k) * E i k = E i j * E j k)
    (p q : Setoid I) :
    partitionProjection E p * partitionProjection E q = partitionProjection E (p ⊔ q) := by
  let X := partitionProjection E p * partitionProjection E q
  have absorbs : ∀ i j, (p ⊔ q) i j → X * E i j = X := by
    intro i j hij
    rw [Setoid.sup_eq_eqvGen] at hij
    apply absorb_equivalenceClosure refl symm trans ?_ hij
    intro a b h
    rcases h with hp | hq
    · dsimp only [X]
      rw [mul_right_comm, partitionProjection_absorb idem hp]
    · dsimp only [X]
      rw [mul_assoc, partitionProjection_absorb idem hq]
  have absorbJoin : X * partitionProjection E (p ⊔ q) = X :=
    absorb_prod E X _ fun ij h => absorbs ij.1 ij.2 (Finset.mem_filter.mp h).2
  have absorbLeft : partitionProjection E (p ⊔ q) * partitionProjection E p =
      partitionProjection E (p ⊔ q) :=
    absorb_prod E _ _ fun ij h => partitionProjection_absorb idem
      (show (p ⊔ q) ij.1 ij.2 from (le_sup_left : p ≤ p ⊔ q) (Finset.mem_filter.mp h).2)
  have absorbRight : partitionProjection E (p ⊔ q) * partitionProjection E q =
      partitionProjection E (p ⊔ q) :=
    absorb_prod E _ _ fun ij h => partitionProjection_absorb idem
      (show (p ⊔ q) ij.1 ij.2 from (le_sup_right : q ≤ p ⊔ q) (Finset.mem_filter.mp h).2)
  change X = _
  rw [← absorbJoin, mul_comm X]
  dsimp only [X]
  rw [← mul_assoc, absorbLeft, absorbRight]

end SymPlGH.CopyPartition
