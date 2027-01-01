module

public import SymPlGH.Source.GeneratedComponentSum
public import SymPlGH.Source.Permutation.PermutationOrbitRestriction
public import SymPlGH.Source.Permutation.PermutationIsolatedPairFace

/-!
# Restriction to an invariant part of a two-permutation system

When both generators preserve a predicate, the system is the
disjoint sum of its restriction to that predicate and its complement.
This avoids an order-dependent finite deletion trace when removing a
set of isolated components. The exact face and component relations on
the surviving carrier follow from the same partition.
-/

@[expose] public section

namespace SymPlGH.Source.PermutationSystem

open scoped Classical

variable {α : Type*}

/-- Both generators restricted to an invariant part. -/
def invariantPart
    (system : PermutationSystem α) (p : α → Prop)
    (hleft : ∀ x, p (system.left x) ↔ p x)
    (hright : ∀ x, p (system.right x) ↔ p x) :
    PermutationSystem {x // p x} where
  left := system.left.subtypePerm hleft
  right := system.right.subtypePerm hright

/-- An invariant subset and its complement form the original system
by a literal sum isomorphism. -/
noncomputable def invariantPartitionIsomorphism
    (system : PermutationSystem α) (p : α → Prop)
    (hleft : ∀ x, p (system.left x) ↔ p x)
    (hright : ∀ x, p (system.right x) ↔ p x) :
    Isomorphism
      ((system.invariantPart p hleft hright).sum
        (system.invariantPart (fun x => ¬p x)
          (fun x => not_congr (hleft x))
          (fun x => not_congr (hright x))))
      system where
  pointEquiv := Equiv.sumCompl p
  left_commutes := by
    intro point
    cases point with
    | inl point =>
        simp [sum, invariantPart, Equiv.Perm.subtypePerm_apply]
    | inr point =>
        simp [sum, invariantPart, Equiv.Perm.subtypePerm_apply]
  right_commutes := by
    intro point
    cases point with
    | inl point =>
        simp [sum, invariantPart, Equiv.Perm.subtypePerm_apply]
    | inr point =>
        simp [sum, invariantPart, Equiv.Perm.subtypePerm_apply]

end SymPlGH.Source.PermutationSystem
