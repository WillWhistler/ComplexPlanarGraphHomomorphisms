module

public import SymPlGH.Source.Permutation.PermutationSwapOrbit

/-!
# A split transposition refines, rather than merges, old cycles

When the two transposed targets were in one old cycle, every cycle of
the new permutation is contained in an old cycle. This elementary
direction is useful when a planar vertex join splits an existing face:
old face classes cannot merge inside one connected component.
-/

@[expose] public section

namespace SymPlGH.Source.Permutation

variable {α : Type*} [Finite α] [DecidableEq α]

/-- Swapping two points in one permutation cycle cannot join any two
previously distinct cycles. -/
theorem sameCycle_of_sameCycle_swap_mul_of_sameCycle
    (permutation : Equiv.Perm α) (first second : α)
    (hselected : permutation.SameCycle first second)
    (left right : α)
    (hjoined :
      (Equiv.swap first second * permutation).SameCycle left right) :
    permutation.SameCycle left right := by
  let joined := Equiv.swap first second * permutation
  have hstep (source target : α)
      (hmove : OrbitStep joined source target) :
      Relation.EqvGen (OrbitStep permutation) source target := by
    change joined source = target at hmove
    subst target
    have hold : permutation.SameCycle source (permutation source) :=
      (Equiv.Perm.sameCycle_apply_right).mpr
        (Equiv.Perm.SameCycle.refl permutation source)
    have hswitch : permutation.SameCycle
        (permutation source)
        (Equiv.swap first second (permutation source)) := by
      by_cases hfirst : permutation source = first
      · rw [hfirst, Equiv.swap_apply_left]
        exact hselected
      · by_cases hsecond : permutation source = second
        · rw [hsecond, Equiv.swap_apply_right]
          exact hselected.symm
        · rw [Equiv.swap_apply_of_ne_of_ne hfirst hsecond]
    apply (eqvGen_orbitStep_iff_sameCycle permutation source
      (joined source)).2
    change permutation.SameCycle source
      (Equiv.swap first second (permutation source))
    exact hold.trans hswitch
  have hpath : Relation.EqvGen (OrbitStep joined) left right :=
    (eqvGen_orbitStep_iff_sameCycle joined left right).2 hjoined
  have hsource : Relation.EqvGen (OrbitStep permutation)
      left right :=
    eqvGen_map_of_rel (fun point => point) hstep hpath
  exact (eqvGen_orbitStep_iff_sameCycle permutation left right).1
    hsource

end SymPlGH.Source.Permutation

namespace SymPlGH.Source.Permutation

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A merge swap can connect two old cycles only if they are the two
cycles containing its selected points. Excluding those cross cases
recovers the original cycle relation. -/
theorem sameCycle_of_sameCycle_swap_mul_of_not_cross
    (permutation : Equiv.Perm α) (first second left right : α)
    (hselected : ¬permutation.SameCycle first second)
    (hjoined :
      (Equiv.swap first second * permutation).SameCycle left right)
    (hcrossFirst : ¬(permutation.SameCycle left first ∧
      permutation.SameCycle right second))
    (hcrossSecond : ¬(permutation.SameCycle left second ∧
      permutation.SameCycle right first)) :
    permutation.SameCycle left right := by
  let firstClass : OrbitQuotient permutation := ⟦first⟧
  let secondClass : OrbitQuotient permutation := ⟦second⟧
  let leftClass : OrbitQuotient permutation := ⟦left⟧
  let rightClass : OrbitQuotient permutation := ⟦right⟧
  have hnormalize := normaliseMergedOrbit_eq_of_joined_sameCycle
    hselected hjoined
  have hfirstNeSecond : firstClass ≠ secondClass := by
    intro heq
    exact hselected (Quotient.eq.mp heq)
  by_cases hleftSecond : leftClass = secondClass
  · by_cases hrightSecond : rightClass = secondClass
    · exact Quotient.eq.mp (hleftSecond.trans hrightSecond.symm)
    · have hfirstRight : firstClass = rightClass := by
        simpa [normaliseMergedOrbit, firstClass, secondClass,
          leftClass, rightClass, hleftSecond, hrightSecond]
          using hnormalize
      exact False.elim (hcrossSecond ⟨Quotient.eq.mp hleftSecond,
        Quotient.eq.mp hfirstRight.symm⟩)
  · by_cases hrightSecond : rightClass = secondClass
    · have hleftFirst : leftClass = firstClass := by
        simpa [normaliseMergedOrbit, firstClass, secondClass,
          leftClass, rightClass, hleftSecond, hrightSecond]
          using hnormalize
      exact False.elim (hcrossFirst ⟨Quotient.eq.mp hleftFirst,
        Quotient.eq.mp hrightSecond⟩)
    · have heq : leftClass = rightClass := by
        simpa [normaliseMergedOrbit, firstClass, secondClass,
          leftClass, rightClass, hleftSecond, hrightSecond]
          using hnormalize
      exact Quotient.eq.mp heq

end SymPlGH.Source.Permutation
