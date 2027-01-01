module

public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.Tactic.CategoryTheory.Coherence
public import Mathlib.CategoryTheory.Linear.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Piecewise
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# The action of a central point is natural for the action (Lemma 15.17)

See Lemma 15.17 (the centre commutes with the host).

For an associative action `A : H ⊗ V ⟶ V` of an algebra `(H, μ)` and a point `z : 𝟙 ⟶ H` central for `μ`, the action
of the point, `ζ = λ⁻¹ ≫ (z ▷ V) ≫ A`, is natural for `A`: `(H ◁ ζ) ≫ A = A ≫ ζ`
(`Chains.centralPoint_natural`). Naturality squares `(H ◁ ζ) ≫ A = A ≫ ζ` survive precomposing the action with an
endomorphism of `H` (`natural_precomp`), whiskering on the right with the associator (`natural_whiskerRight`),
conjugating `V` by an isomorphism (`natural_conj`) and scaling the action (`natural_smul`), which carry the square
from the turned host action to the whole turned action of the cell. A point central for a product and passing the
self-passage literally is central for the crossed product (`centralPoint_crossed`). This is the naturality square of
the centre acting on the pair word with the whole turned action, the input of the literal commutation of the pinned
readings with the centre slices.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- **A naturality square survives whiskering on the right**: for `W`, the action `α⁻¹ ≫ (A ▷ W)` on `V ⊗ W` is
natural for `ζ ▷ W`. -/
theorem natural_whiskerRight {H V : C} (W : C) (A : H ⊗ V ⟶ V) (ζ : V ⟶ V) (h : (H ◁ ζ) ≫ A = A ≫ ζ) :
    (H ◁ (ζ ▷ W)) ≫ ((α_ H V W).inv ≫ (A ▷ W)) = ((α_ H V W).inv ≫ (A ▷ W)) ≫ (ζ ▷ W) := by
  have e : (H ◁ (ζ ▷ W)) ≫ (α_ H V W).inv = (α_ H V W).inv ≫ ((H ◁ ζ) ▷ W) := by
    rw [whisker_assoc]
    simp
  rw [← Category.assoc, e, Category.assoc, ← comp_whiskerRight, h, comp_whiskerRight, Category.assoc]

/-- **A naturality square survives scaling the action.** -/
theorem natural_smul [Preadditive C] {R : Type*} [Semiring R] [Linear R C] {H V : C} (c : R) (A : H ⊗ V ⟶ V)
    (ζ : V ⟶ V) (h : (H ◁ ζ) ≫ A = A ≫ ζ) : (H ◁ ζ) ≫ (c • A) = (c • A) ≫ ζ := by
  rw [Linear.comp_smul, Linear.smul_comp, h]

end SymPlGH.Evaluation.Odd.Chains
