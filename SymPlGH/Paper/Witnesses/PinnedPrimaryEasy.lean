module

public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticCoset

/-!
# Quadratic coset marks: point supports and scalar multiples

Two facts about the class `GroupCopyEasyMark` of functions on a finite abelian
group that are zero or one nonzero scalar times a quadratic phase on one coset:

* a function vanishing outside one point is in the class (the coset of the
  trivial subgroup, with the constant phase);
* a nonzero scalar multiple of a function in the class is in the class.

And one fact about rectangular factorizations: two factorizations
`f(a) g(x) = f'(a) g'(x)` of one function that is not identically zero have
proportional first factors.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open SymPlGH.Core

variable {A : Type*} [AddCommGroup A]

/-- The constant phase `1` on the trivial subgroup is quadratic. -/
theorem quadraticPhase_bot : GroupCopyQuadraticPhase (⊥ : AddSubgroup A) (fun _ => (1 : ℂ)) where
  at_zero := rfl
  norm_one _ := norm_one
  polar_add_left _ _ _ := by simp [groupCopyPolarization]
  polar_add_right _ _ _ := by simp [groupCopyPolarization]

/-- A function vanishing outside one point is a quadratic coset mark. -/
theorem groupCopyEasyMark_of_point (f : A → ℂ) (a₀ : A) (outside : ∀ a, a ≠ a₀ → f a = 0) :
    GroupCopyEasyMark f := by
  by_cases hz : f a₀ = 0
  · left
    funext a
    by_cases h : a = a₀
    · rw [h, hz]; rfl
    · exact outside a h
  · right
    refine ⟨⟨⊥, a₀, f a₀, hz, fun _ => 1, quadraticPhase_bot, fun x => ?_, fun a ha => ?_⟩⟩
    · have hx : x.val = 0 := (AddSubgroup.mem_bot).mp x.2
      rw [hx, add_zero, mul_one]
    · refine outside a fun h => ha ?_
      rw [h, sub_self]
      exact (⊥ : AddSubgroup A).zero_mem

/-- A nonzero scalar multiple of a quadratic coset mark is one. -/
theorem GroupCopyEasyMark.const_mul {f : A → ℂ} (hf : GroupCopyEasyMark f) {c : ℂ} (hc : c ≠ 0) :
    GroupCopyEasyMark (fun a => c * f a) := by
  rcases hf with hz | hne
  · left
    funext a
    rw [hz]
    exact mul_zero c
  · obtain ⟨mark⟩ := hne
    right
    exact ⟨⟨mark.subgroup, mark.shift, c * mark.scalar, mul_ne_zero hc mark.scalar_ne_zero,
        mark.phase,
      mark.phase_quadratic, fun x => by rw [mark.on_coset x, mul_assoc],
      fun a ha => by rw [mark.outside_coset a ha, mul_zero]⟩⟩

/-- Two rectangular factorizations of a function which is not identically zero
have proportional first factors. -/
theorem exists_ratio_of_factorizations {α β K : Type*} [Field K] (f f' : α → K) (g g' : β → K)
    (same : ∀ a x, f a * g x = f' a * g' x) (a₀ : α) (x₀ : β) (live : f' a₀ * g' x₀ ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ∀ a, f a = c * f' a := by
  have hg : g x₀ ≠ 0 := by
    intro h
    apply live
    rw [← same, h, mul_zero]
  have hg' : g' x₀ ≠ 0 := right_ne_zero_of_mul live
  refine ⟨g' x₀ / g x₀, div_ne_zero hg' hg, fun a => ?_⟩
  field_simp
  rw [same, mul_comm]

end SymPlGH.Paper.Witnesses
