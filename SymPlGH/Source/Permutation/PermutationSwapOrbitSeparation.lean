module

public import SymPlGH.Source.Permutation.PermutationSwapOrbit

/-!
# Separation of unselected orbits after a merge swap

When two distinct permutation cycles are merged by a target swap, two
old points outside the removed second cycle remain in different new
cycles if their old cycles were different.  This follows directly from
the normalised-orbit quotient, and is needed to certify that
later gadget ports remain distinct after an initial attachment.
-/

@[expose] public section

namespace SymPlGH.Source.Permutation

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The first merge cannot join two other old cycles. Both displayed
points avoid the old cycle of `secondTarget`. -/
theorem not_sameCycle_swap_mul_of_avoids_second
    (permutation : Equiv.Perm α)
    (firstTarget secondTarget left right : α)
    (hselectedSeparate :
      ¬permutation.SameCycle firstTarget secondTarget)
    (hleftAvoids : ¬permutation.SameCycle left secondTarget)
    (hrightAvoids : ¬permutation.SameCycle right secondTarget)
    (hseparate : ¬permutation.SameCycle left right) :
    ¬(Equiv.swap firstTarget secondTarget * permutation).SameCycle
      left right := by
  intro hjoined
  have hnormal := normaliseMergedOrbit_eq_of_joined_sameCycle
    hselectedSeparate hjoined
  have hleftClass :
      (⟦left⟧ : OrbitQuotient permutation) ≠
        (⟦secondTarget⟧ : OrbitQuotient permutation) :=
    orbitClass_ne_of_not_sameCycle hleftAvoids
  have hrightClass :
      (⟦right⟧ : OrbitQuotient permutation) ≠
        (⟦secondTarget⟧ : OrbitQuotient permutation) :=
    orbitClass_ne_of_not_sameCycle hrightAvoids
  simp only [normaliseMergedOrbit,
    ite_eq_right hleftClass, ite_eq_right hrightClass] at hnormal
  exact hseparate (Quotient.exact hnormal)

end SymPlGH.Source.Permutation
