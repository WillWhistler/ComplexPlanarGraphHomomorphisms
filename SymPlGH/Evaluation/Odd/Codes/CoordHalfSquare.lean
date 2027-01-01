module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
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
# The half square of an action of coordinates acting by two legs (Lemma 15.17)

See Lemma 15.17.

When the coordinates `w` of the opened word split as `e w = (a, b)` and act as `R_a ⊗ L_b`, a half square of the right
leg, `B_(y h) R_a = Σ q(a₁, y)(y₂, a) R_(a₁) B_(y₂ h)`, is the half square of the action of the coordinates with the
passage `q` lifted to the coordinates, literal on the second factor (`coordHalfSquare_of_legs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix
open scoped Kronecker

variable {W A₁ A₂ H Y₁ Y₂ : Type} [Fintype W] [DecidableEq W] [Fintype A₁] [DecidableEq A₁] [Fintype A₂]
  [DecidableEq A₂] [Fintype H] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]

/-- The Kronecker product distributes over a finite sum in the first factor. -/
theorem sum_kronecker_half {ι : Type} (s : Finset ι) {a b c d : Type} (M : ι → Matrix a b ℂ) (N : Matrix c d ℂ) :
    (∑ i ∈ s, M i) ⊗ₖ N = ∑ i ∈ s, M i ⊗ₖ N := by
  ext ⟨x, z⟩ ⟨y, w⟩
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

/-- **The passage of the right leg lifted to the coordinates**, literal on the coordinates of the second factor. -/
def liftLegPass (e : W ≃ A₁ × A₂) (qJ : Matrix (A₁ × H) (H × A₁) ℂ) : Matrix (W × H) (H × W) ℂ :=
  fun p r => qJ ((e p.1).1, p.2) (r.1, (e r.2).1) * if (e p.1).2 = (e r.2).2 then 1 else 0

/-- **The half square of an action of coordinates by two legs from the half square of the right leg**
(Lemma 15.17). -/
theorem coordHalfSquare_of_legs (e : W ≃ A₁ × A₂) (R : A₁ → Matrix Y₁ Y₁ ℂ) (L : A₂ → Matrix Y₂ Y₂ ℂ)
    (A : W → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (hA : ∀ w, A w = R (e w).1 ⊗ₖ L (e w).2)
    (B : H → H → Matrix Y₁ Y₁ ℂ) (qJ : Matrix (A₁ × H) (H × A₁) ℂ)
    (hR : ∀ y h a, B y h * R a = ∑ y₂, ∑ a₁, qJ (a₁, y) (y₂, a) • (R a₁ * B y₂ h)) (y h : H) (w : W) :
    (B y h ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) * A w =
      ∑ y₂, ∑ w₁, liftLegPass e qJ (w₁, y) (y₂, w) • (A w₁ * (B y₂ h ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) := by
  rw [hA, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hR]
  simp only [sum_kronecker_half, Matrix.smul_kronecker]
  refine Finset.sum_congr rfl fun y₂ _ => ?_
  rw [← Equiv.sum_comp e.symm]
  rw [Fintype.sum_prod_type]
  simp only [liftLegPass, Equiv.apply_symm_apply, hA]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [Finset.sum_eq_single (e w).2 (fun b _ hb => by simp only [hb, ite_false, mul_zero, zero_smul])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [ite_true, mul_one]
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]

end SymPlGH.Evaluation.Odd.Codes
