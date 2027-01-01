module

public import SymPlGH.Core.Native.NativeBankedOwner

/-!
# Occupied current inputs of a swept region

Normalize the actual ordered input vacua of the fused body.
Its exterior old word stays in its original order. The new body
has one optional input from each shore.
-/

@[expose] public section

namespace SymPlGH.NativeOwner.CurrentBanks

open CategoryTheory MonoidalCategory FixedReference PhysicalPassage

variable {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
variable {R L : Type*} (bank : CurrentBanks host R L)
variable {U W : C} {u : Passages host U} {w : Passages host W}

/-- An ordered old body, with its issued vacua followed by its
original exposed old inputs, becomes an owner with two slots. -/
def retireRegion (slots : List (Option R ⊕ Option L))
    (body : (bank.rosterEntry slots).carrier ⊗ U ⟶ W)
    (passes : Natural (pair (bank.rosterEntry slots).passage u) w body) :
    Owner bank u w := by
  let expansion := bank.expandRoster slots
  have expanded : Natural (pair (bank.packed expansion.1).passage u)
      (pair (bank.rosterEntry slots).passage u) (expansion.2.hom ▷ U) := by
    simpa only [tensorHom_id] using natural_tensor expansion.2.natural (natural_id u)
  exact ⟨expansion.1, (expansion.2.hom ▷ U) ≫ body, natural_comp expanded passes⟩

end SymPlGH.NativeOwner.CurrentBanks
