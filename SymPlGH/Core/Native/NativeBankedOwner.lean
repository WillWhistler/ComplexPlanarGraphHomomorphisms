module

public import SymPlGH.Core.Native.NativeCurrentBankExpansion
public import SymPlGH.Core.Native.NativeOwnerNaturality

/-!
# Old owners with two optional current vacua

An ordered owner can be composed or tensored using its fixed bank
and the actual transport of the second owner's vacua.
-/

@[expose] public section

namespace SymPlGH.NativeOwner

open CategoryTheory MonoidalCategory FixedReference PhysicalPassage

variable {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
variable {R L : Type*} (B : CurrentBanks host R L)

/-- A body stores its exact old input and output, together with its
two physical passage equations and its two bank labels. -/
structure Owner {U V : C} (input : Passages host U) (output : Passages host V) where
  slots : Option R × Option L
  body : (B.packed slots).carrier ⊗ U ⟶ V
  natural : Natural (pair (B.packed slots).passage input) output body

/-- The transport of a pair of current slots through a live old input. -/
structure SlotTransport {X : C} (input : Passages host X) (slots : Option R × Option L) where
  target : Option R × Option L
  passage : X ⊗ (B.packed slots).carrier ≅ (B.packed target).carrier ⊗ X
  natural : Natural (pair input (B.packed slots).passage)
    (pair (B.packed target).passage input) passage.hom
  vacuum : (ρ_ X).inv ≫ X ◁ (B.packed slots).vacuum ≫ passage.hom =
    feed (B.packed target).vacuum X

namespace Owner

variable {B} {U V W X Y : C}
variable {u : Passages host U} {v : Passages host V} {w : Passages host W}
variable {x : Passages host X} {y : Passages host Y}

/-- Read the owner at the two marked vacua. -/
def value (D : Owner B u v) : U ⟶ V :=
  feed (B.packed D.slots).vacuum U ≫ D.body

/-- The composite of two owners. -/
def comp (D : Owner B u v) (E : Owner B v w) : Owner B u w :=
  let e := B.expandChildren E.slots D.slots
  ⟨e.1, compBody e.2.hom D.body E.body, compBody_natural e.2.natural D.natural E.natural⟩

/-- The tensor product of two owners. -/
def tensor (D : Owner B u v) (E : Owner B x y) (t : SlotTransport B u E.slots) :
    Owner B (pair u x) (pair v y) :=
  let e := B.expandChildren D.slots t.target
  ⟨e.1, tensorBody e.2.hom t.passage.inv D.body E.body,
    tensorBody_natural t.passage t.natural e.2.natural D.natural E.natural⟩

/-- The value of a tensor product of owners is the tensor product of their values. -/
theorem value_tensor (D : Owner B u v) (E : Owner B x y) (t : SlotTransport B u E.slots) :
    (D.tensor E t).value = D.value ⊗ₘ E.value :=
  let e := B.expandChildren D.slots t.target
  feed_tensorBody (B.packed e.1).vacuum (B.packed D.slots).vacuum (B.packed E.slots).vacuum
    (B.packed t.target).vacuum e.2.hom e.2.vacuum t.passage t.vacuum D.body E.body

end Owner
end SymPlGH.NativeOwner
