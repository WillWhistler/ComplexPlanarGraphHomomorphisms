module

public import Mathlib.Data.Fin.Basic
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Data.Int.DivMod
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Ternary closure commutes with coordinate projection

Dyer–Richerby's frame algorithm repeatedly closes a finite set of
full tuples under a fixed Mal'tsev operation, retaining one witness
per projected tuple. The semantic justification is more general than
the Mal'tsev identities: any homomorphism of ternary algebras sends
the generated closure onto the closure of the image. Coordinate
projection is such a homomorphism for pointwise operations.

This file proves the equality of relations. It supplies no finite
enumeration or time bound for the frame algorithm.
-/

@[expose] public section

namespace SymPlGH.Core

/-- The least relation containing `seed` and closed under `operation`. -/
inductive TernaryClosure {α : Type*}
    (operation : α → α → α → α) (seed : α → Prop) : α → Prop
  | of_seed {x} : seed x → TernaryClosure operation seed x
  | combine {x y z} :
      TernaryClosure operation seed x →
      TernaryClosure operation seed y →
      TernaryClosure operation seed z →
      TernaryClosure operation seed (operation x y z)

/-- A homomorphism takes a generated tuple to the closure of the
image of the generators. -/
theorem TernaryClosure.map
    {α β : Type*}
    (operation : α → α → α → α)
    (targetOperation : β → β → β → β)
    (seed : α → Prop) (f : α → β)
    (hom : ∀ x y z,
      f (operation x y z) =
        targetOperation (f x) (f y) (f z))
    {x : α} (hx : TernaryClosure operation seed x) :
    TernaryClosure targetOperation
      (fun value => ∃ source, seed source ∧ f source = value)
      (f x) := by
  induction hx with
  | of_seed hseed =>
      exact .of_seed ⟨_, hseed, rfl⟩
  | @combine x y z _ _ _ ihx ihy ihz =>
      rw [hom]
      exact .combine ihx ihy ihz

/-- Coordinatewise action of one ternary operation on assignments. -/
def tupleTernaryOperation {D : Type*} {n : ℕ}
    (operation : D → D → D → D)
    (first second third : Fin n → D) : Fin n → D :=
  fun i => operation (first i) (second i) (third i)

end SymPlGH.Core
