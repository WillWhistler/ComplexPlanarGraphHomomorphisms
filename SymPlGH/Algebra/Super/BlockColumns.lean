module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Data.Matrix.Mul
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
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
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
# Matrices assembled from blocks of columns

For a family of matrices `G i : Matrix n κ ℂ`, the matrix `W` with columns `(i, μ) ↦ G i · e_μ`
satisfies `(Wᴴ X W)_{(i,μ),(j,ν)} = (G iᴴ X G j)_{μν}` and `W Wᴴ = ∑_i G i G iᴴ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Algebra.Super

open Matrix
open scoped BigOperators

variable {n ι κ : Type} [Fintype n] [Fintype ι] [Fintype κ]

/-- The matrix with column blocks `G i`. -/
def blockCols (G : ι → Matrix n κ ℂ) : Matrix n (ι × κ) ℂ := Matrix.of fun a iμ => G iμ.1 a iμ.2

/-- The `((i, μ), (j, ν))` entry of `(blockCols G)ᴴ * X * blockCols G` is the `(μ, ν)` entry of `(G
    i)ᴴ * X * G j`. -/
theorem blockCols_conj (G : ι → Matrix n κ ℂ) (X : Matrix n n ℂ) (i j : ι) (μ ν : κ) :
    ((blockCols G)ᴴ * X * blockCols G) (i, μ) (j, ν) = ((G i)ᴴ * X * G j) μ ν := by
  simp only [blockCols, Matrix.mul_apply, conjTranspose_apply, of_apply]

/-- The `((i, μ), (j, ν))` entry of the Gram matrix of the block column matrix is the `(μ, ν)`
    entry of `(G i)ᴴ * G j`. -/
theorem blockCols_gram (G : ι → Matrix n κ ℂ) (i j : ι) (μ ν : κ) :
    ((blockCols G)ᴴ * blockCols G) (i, μ) (j, ν) = ((G i)ᴴ * G j) μ ν := by
  simp only [blockCols, Matrix.mul_apply, conjTranspose_apply, of_apply]

/-- The block column matrix times its adjoint is the sum of the blocks times their adjoints. -/
theorem blockCols_range (G : ι → Matrix n κ ℂ) :
    blockCols G * (blockCols G)ᴴ = ∑ i, G i * (G i)ᴴ := by
  ext a b
  simp only [blockCols, Matrix.mul_apply, conjTranspose_apply, of_apply, Matrix.sum_apply,
    Fintype.sum_prod_type]

end SymPlGH.Algebra.Super
