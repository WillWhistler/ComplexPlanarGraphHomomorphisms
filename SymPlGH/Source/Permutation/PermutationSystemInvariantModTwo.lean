module

public import SymPlGH.Source.Permutation.PermutationInvariantModTwo
public import SymPlGH.Source.GeneratedComponents

/-!
# Mod-two functions constant on generated map components

A function invariant under both permutations in a finite generated
component system is precisely a function on its component quotient.
This supplies the `C` dimension in the planar face-potential rank proof.
-/

@[expose] public section

namespace SymPlGH.Source.PermutationSystem

open scoped Classical

variable {α : Type*} (system : PermutationSystem α)

/-- The mod-two submodule of functions constant under both generators. -/
def bothInvariantModTwoSubmodule :
    Submodule (ZMod 2) (α → ZMod 2) where
  carrier := {value |
    (∀ point, value (system.left point) = value point) ∧
    (∀ point, value (system.right point) = value point)}
  zero_mem' := by constructor <;> intro point <;> simp
  add_mem' := by
    intro first second hfirst hsecond
    constructor <;> intro point <;>
      simp [hfirst.1 point, hfirst.2 point,
        hsecond.1 point, hsecond.2 point]
  smul_mem' := by
    intro scalar value hvalue
    constructor <;> intro point <;>
      simp [hvalue.1 point, hvalue.2 point]

/-- Two-generator invariance makes a function constant along every
generated path, including reverse and composite steps. -/
theorem bothInvariant_eq_of_connected
    {value : α → ZMod 2}
    (hvalue : value ∈ system.bothInvariantModTwoSubmodule)
    {first second : α}
    (hconnected : system.Connected first second) :
    value first = value second := by
  induction hconnected with
  | rel first second hstep =>
      rcases hstep with hleft | hright
      · exact (hleft ▸ hvalue.1 first).symm
      · exact (hright ▸ hvalue.2 first).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ihFirst ihSecond =>
      exact ihFirst.trans ihSecond

/-- Read a both-invariant function on the generated component quotient. -/
noncomputable def bothInvariantToComponent :
    system.bothInvariantModTwoSubmodule →ₗ[ZMod 2]
      (system.ComponentQuotient → ZMod 2) where
  toFun value := Quotient.lift value.1
    (fun first second hconnected =>
      system.bothInvariant_eq_of_connected value.2 hconnected)
  map_add' := by
    intro first second
    ext component
    induction component using Quotient.ind
    rfl
  map_smul' := by
    intro scalar value
    ext component
    induction component using Quotient.ind
    rfl

/-- Pull a mod-two component value back to every dart. -/
noncomputable def componentToBothInvariant :
    (system.ComponentQuotient → ZMod 2) →ₗ[ZMod 2]
      system.bothInvariantModTwoSubmodule where
  toFun value := ⟨fun point => value ⟦point⟧, by
    constructor
    · intro point
      have hquot :
          (⟦system.left point⟧ : system.ComponentQuotient) =
            ⟦point⟧ :=
        Quotient.sound (Relation.EqvGen.symm _ _
          (Relation.EqvGen.rel point (system.left point)
            (Or.inl rfl)))
      exact congrArg value hquot
    · intro point
      have hquot :
          (⟦system.right point⟧ : system.ComponentQuotient) =
            ⟦point⟧ :=
        Quotient.sound (Relation.EqvGen.symm _ _
          (Relation.EqvGen.rel point (system.right point)
            (Or.inr rfl)))
      exact congrArg value hquot⟩
  map_add' := by intro first second; ext point; rfl
  map_smul' := by intro scalar value; ext point; rfl

/-- Both-invariant functions are linearly equivalent to arbitrary
functions on generated components. -/
noncomputable def bothInvariantEquivComponent :
    system.bothInvariantModTwoSubmodule ≃ₗ[ZMod 2]
      (system.ComponentQuotient → ZMod 2) :=
  LinearEquiv.ofLinearMap
    system.bothInvariantToComponent
    system.componentToBothInvariant
    (by ext value component; induction component using Quotient.ind; rfl)
    (by ext value point; rfl)

/-- The dimension of the common invariant space is the number of
generated components. -/
theorem finrank_bothInvariantModTwoSubmodule
    [Fintype α] [DecidableEq α] :
    Module.finrank (ZMod 2)
      system.bothInvariantModTwoSubmodule =
        system.componentCount := by
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  rw [LinearEquiv.finrank_eq system.bothInvariantEquivComponent,
    Module.finrank_fintype_fun_eq_card,
    ← Nat.card_eq_fintype_card]
  rfl

end SymPlGH.Source.PermutationSystem
