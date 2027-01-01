module

public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.Data.Complex.Basic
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
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# A multiplicative chart read through an isometry (Lemma 15.16)

Lemma 15.16 (the chart is an algebra map).

For a chart `A : H₀ → E` carrying a product `μ` of `H₀` to the product `n` of `E`, an isometry `I : H₀ → H` with
adjoint-side map `R : H → H₀` (`I ≫ R = 1`) and a product `m = c • n`, the chart `R ≫ A` on `H` carries the product
`(R ⊗ R) ≫ (c • μ) ≫ I` of `H` to `m` (`chart_mul_conj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]

/-- **A multiplicative chart read through an isometry is multiplicative.** -/
theorem chart_mul_conj {H H₀ E : C} (R : H ⟶ H₀) (I : H₀ ⟶ H) (A : H₀ ⟶ E) (μ : H₀ ⊗ H₀ ⟶ H₀)
    (n m : E ⊗ E ⟶ E) (c : ℂ) (hiso : I ≫ R = 𝟙 H₀) (hm : m = c • n) (hA : (A ⊗ₘ A) ≫ n = μ ≫ A) :
    ((R ≫ A) ⊗ₘ (R ≫ A)) ≫ m = ((R ⊗ₘ R) ≫ (c • μ) ≫ I) ≫ R ≫ A := by
  rw [hm, ← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, Linear.comp_smul, hA]
  simp only [Category.assoc, Linear.smul_comp, Linear.comp_smul]
  rw [← Category.assoc I R A, hiso, Category.id_comp]

end SymPlGH.Evaluation.Odd.Chains
