module

public import SymPlGH.Evaluation.Odd.Structure.StatePassCable

/-!
# Carrying a passing state along a map natural for the passages (Section 15)

Lemma 15.17 (the copies of the centre carried to the host by the inclusion of the vacuum
letters), Lemma 15.16.

* `StatePassesThrough.carry`: if `x` passes `a : Z ⊗ U → U ⊗ Z` and `f : Z → Z'` carries `a` to `a'`
  (`(f ⊗ 1) a' = a (1 ⊗ f)`), then `x f` passes `a'`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **A state passing a passage, carried along a map natural for the passages, passes the carried passage.** -/
theorem StatePassesThrough.carry {Z Z' U : C} {x : 𝟙_ C ⟶ Z} {a : Z ⊗ U ⟶ U ⊗ Z} {a' : Z' ⊗ U ⟶ U ⊗ Z'}
    {f : Z ⟶ Z'} (ha : StatePassesThrough x a) (hf : (f ▷ U) ≫ a' = a ≫ (U ◁ f)) :
    StatePassesThrough (x ≫ f) a' := by
  unfold StatePassesThrough at *
  rw [MonoidalCategory.comp_whiskerRight, Category.assoc, hf, reassoc_of% ha, MonoidalCategory.whiskerLeft_comp]

end SymPlGH.Evaluation.Odd.Structure
