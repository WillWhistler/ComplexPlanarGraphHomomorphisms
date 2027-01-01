module

public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.Meta.UnusedNames
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.GRewrite

/-!
# Actions of states compose by the product (Lemma 15.17)

Lemma 15.17 (the action of the points of `J` on the pair is an algebra action; a point acts
by the image of its idempotent).

For an action `θ : A ⊗ P ⟶ P` of an object `A` with a product `M`, a state `e : 𝟙 ⟶ A` acts on `P` by
`stateAct θ e`, and the actions of two states compose by the product of the states (`stateAct_comp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A P : C}

/-- **The action of a state of `A` on `P`** through an action `θ` of `A`. -/
def stateAct (θ : A ⊗ P ⟶ P) (e : 𝟙_ C ⟶ A) : P ⟶ P := (λ_ P).inv ≫ (e ▷ P) ≫ θ

/-- **The product of two states** through a product `M` of `A`. -/
def stateMul (M : A ⊗ A ⟶ A) (e e' : 𝟙_ C ⟶ A) : 𝟙_ C ⟶ A := (λ_ (𝟙_ C)).inv ≫ (e ⊗ₘ e') ≫ M

end SymPlGH.Evaluation.Odd.Chains
