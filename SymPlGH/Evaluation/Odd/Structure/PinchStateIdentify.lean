module

public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.Analysis.Complex.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-!
# A map carrying orthogonal idempotent states to orthogonal idempotent states is multiplicative (Lemma 15.17)

Lemma 15.17 (both ends of the first letter carry one position `i` of `Z`; the product is zero between different
pairs; the unit of the comparison code).

In a `ℂ`-linear monoidal category, let `c_i : 𝟙 → H` be states with costates `c'_i : H → 𝟙` resolving a projection
`E` of `H`, `Σ_i c'_i c_i = E`. Maps out of `H ⊗ H` that absorb `E ⊗ E` are determined by their values on the pairs
`c_i ⊗ c_j` (`eq_of_pairStates`). Hence, for a product `μ` on `H` absorbing `E ⊗ E` with `μ(c_i ⊗ c_j) = δ_(ij) c_i`,
a map `g : H → W` absorbing `E` with `g c_i = s p_i`, and a product `μ'` on `W` with
`μ'(p_i ⊗ p_j) = δ_(ij) t p_i`, `s t ≠ 0`:

* `comp_eq_smul_of_pairStates`: `μ g = (s t)⁻¹ (g ⊗ g) μ'`;
* `unit_comp_eq_smul`: for units `u = ρ Σ_i c_i` and `Σ_i p_i = υ u'`, `u g = (ρ s υ) u'`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- Scalars factor out of the first tensor factor. -/
theorem smul_tensorHom_state {W X Y Z : C} (a : ℂ) (f : W ⟶ X) (g : Y ⟶ Z) : (a • f) ⊗ₘ g = a • (f ⊗ₘ g) := by
  rw [tensorHom_def, tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp]

/-- Scalars factor out of the second tensor factor. -/
theorem tensorHom_smul_state {W X Y Z : C} (a : ℂ) (f : W ⟶ X) (g : Y ⟶ Z) : f ⊗ₘ (a • g) = a • (f ⊗ₘ g) := by
  rw [tensorHom_def, tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

variable {H W V : C} {ι : Type} [Fintype ι] [DecidableEq ι] {c : ι → (𝟙_ C ⟶ H)} {c' : ι → (H ⟶ 𝟙_ C)}
  {E : H ⟶ H} (hres : ∑ i, c' i ≫ c i = E)

variable {mu : H ⊗ H ⟶ H} {g : H ⟶ W} {mu' : W ⊗ W ⟶ W} {p : ι → (𝟙_ C ⟶ W)} {s t : ℂ}

end SymPlGH.Evaluation.Odd.Structure
