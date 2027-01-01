module

public import SymPlGH.Source.Permutation.PermutationOrbitQuotient

/-!
# Orbit-quotient transport along a permutation conjugacy

An equivalence intertwining two permutations induces an equivalence
of their orbit quotients. The pointwise formula is recorded for use
with row and numeric-dart presentations.
-/

@[expose] public section

namespace SymPlGH.Source.Permutation

variable {α β : Type*}

/-- Transport whole permutation orbits along a point renumbering. -/
def orbitQuotientCongr
    {first : Equiv.Perm α} {second : Equiv.Perm β}
    (renumber : α ≃ β)
    (hintertwines : ∀ point,
      renumber (first point) =
        second (renumber point)) :
    OrbitQuotient first ≃ OrbitQuotient second := by
  have hinverse : ∀ point,
      renumber.symm (second point) =
        first (renumber.symm point) := by
    intro point
    apply renumber.injective
    simpa using (hintertwines (renumber.symm point)).symm
  refine {
    toFun := Quotient.lift (fun point => ⟦renumber point⟧) ?_
    invFun := Quotient.lift (fun point => ⟦renumber.symm point⟧) ?_
    left_inv := ?_
    right_inv := ?_
  }
  · intro firstPoint secondPoint hsame
    exact Quotient.sound
      ((sameCycle_congr renumber hintertwines
        firstPoint secondPoint).mp hsame)
  · intro firstPoint secondPoint hsame
    exact Quotient.sound
      ((sameCycle_congr renumber.symm hinverse
        firstPoint secondPoint).mp hsame)
  · intro orbit
    refine Quotient.inductionOn orbit ?_
    intro point
    simp
  · intro orbit
    refine Quotient.inductionOn orbit ?_
    intro point
    simp

/-- The orbit quotient map of an intertwining renumbering sends the orbit of a point to the orbit
    of its image. -/
@[simp] theorem orbitQuotientCongr_apply
    {first : Equiv.Perm α} {second : Equiv.Perm β}
    (renumber : α ≃ β)
    (hintertwines : ∀ point,
      renumber (first point) =
        second (renumber point))
    (point : α) :
    orbitQuotientCongr renumber hintertwines
      (⟦point⟧ : OrbitQuotient first) =
        (⟦renumber point⟧ : OrbitQuotient second) := rfl

end SymPlGH.Source.Permutation
