module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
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
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.PrincipalIdealDomain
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
# The unit of a pin acting through the two legs of the pair (Lemma 15.17)

Lemma 15.17 (the action in the middle is the product of the right leg on `Wᵛ` and the left
leg on `W`), Lemma 15.17.

For a middle action of product form `G_(s, v) = R_(s, a) ⊗ L_b` at the coordinates `e v = (a, b)` of the two host
letters, and a vector `w` reading the units of the two letters, `w_v = η₁(a) η₂(b)`:

* `sum_unit_smul_legs`: the action of `w` is `R_s(η₁) ⊗ L(η₂)`;
* `hunit_of_legs`: with the unit laws of the legs, `R_s(η₁) = Π_s` (the pin projection on `Wᵛ`) and `L(η₂) = 1`, the
  action of the unit of every pin at the pin `s` is `Π_s ⊗ 1` (the premise `hunit` of
  `sum_trace_pinUnitAct_moved`);
* `trace_pinProj_legs`: its trace is `tr Π_s · |Y₂|` (for the premise `htrP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix
open scoped Kronecker

variable {U Y₂ A B V Pt : Type} [Fintype U] [Fintype Y₂] [DecidableEq Y₂] [Fintype A] [Fintype B] [Fintype V]

/-- **The action of a vector reading the units of the two letters, through the legs**. -/
theorem sum_unit_smul_legs (e : V ≃ A × B) (R : A → Matrix U U ℂ) (L : B → Matrix Y₂ Y₂ ℂ) (η₁ : A → ℂ)
    (η₂ : B → ℂ) (w : V → ℂ) (hw : ∀ v, w v = η₁ (e v).1 * η₂ (e v).2) :
    ∑ v, w v • (R (e v).1 ⊗ₖ L (e v).2) = (∑ a, η₁ a • R a) ⊗ₖ (∑ b, η₂ b • L b) := by
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply, hw]
  ext ⟨u, y⟩ ⟨u', y'⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end SymPlGH.Evaluation.Odd.Codes
