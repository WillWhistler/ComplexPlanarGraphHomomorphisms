module

public import SymPlGH.Problem.Projecting.ProjectingSpiderAlgebra
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Analysis.Complex.Basic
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
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Data.Fintype.Order
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-!
# A regular unitary matrix supplies the spider basis pair

For the projecting-half block, the forward matrix
is `G` and the dual entries are its complex conjugates. Matrix
unitarity gives exactly the finite orthogonality needed by the spider
chain. The stated column-sum hypothesis handles isolated column
vertices. Construction of `G` from a projecting half is separate.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider

open scoped BigOperators Matrix

variable {q : ℕ}

/-- The spider basis pair of a unitary matrix whose columns sum to one, with the conjugate as dual. -/
noncomputable def BasisPair.ofRegularUnitary
    (G : Matrix (Fin q) (Fin q) ℂ)
    (hunitary : G.conjTranspose * G = 1)
    (hcolumns : ∀ r : Fin q,
      (∑ y : Fin q, G y r) = 1) :
    BasisPair ℂ q where
  forward := G
  dual := fun y r => star (G y r)
  orthogonal := by
    intro r s
    have hentry := congrArg (fun M : Matrix (Fin q) (Fin q) ℂ =>
      M s r) hunitary
    have hentry' :
        (∑ y : Fin q, star (G y s) * G y r) =
          if s = r then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply]
        using hentry
    calc
      (∑ y : Fin q, G y r * star (G y s)) =
          ∑ y : Fin q, star (G y s) * G y r := by
        apply Finset.sum_congr rfl
        intro y _
        exact mul_comm _ _
      _ = if s = r then 1 else 0 := hentry'
      _ = if r = s then 1 else 0 := by simp [eq_comm]
  columnSum := hcolumns

/-- The unary weight transformed by the matrix `G`. -/
def transformedUnary
    (G : Matrix (Fin q) (Fin q) ℂ)
    (g : Fin q → ℂ) (colour : Fin q) : ℂ :=
  ∑ r : Fin q, G colour r * g r

/-- The one-leg spider is the transformed unary. -/
theorem ofRegularUnitary_spider_singleton
    (G : Matrix (Fin q) (Fin q) ℂ)
    (hunitary : G.conjTranspose * G = 1)
    (hcolumns : ∀ r : Fin q,
      (∑ y : Fin q, G y r) = 1)
    (g : Fin q → ℂ) (colour : Fin q) :
    (BasisPair.ofRegularUnitary G hunitary hcolumns).spider
      g [colour] = transformedUnary G g colour := by
  rw [spider_singleton]
  apply Finset.sum_congr rfl
  intro r _
  exact mul_comm _ _

/-- One physical triangle in the Eulerian graph, with the two outer
edges labelled by `H` and the edge between outputs by its conjugate. -/
def physicalTriangle
    (H : Matrix (Fin q) (Fin q) ℂ)
    (inner first second : Fin q) : ℂ :=
  H inner first * H inner second * star (H first second)

/-- The explicit triangle identity, oriented for
the spider compiler. This is supplied by the projecting-half basis
construction; unitarity alone does not imply it. -/
def TriangleLaw
    (H G : Matrix (Fin q) (Fin q) ℂ) : Prop :=
  ∀ inner first second : Fin q,
    physicalTriangle H inner first second =
      (q : ℂ) *
        (∑ r : Fin q,
          star (G inner r) * G first r * G second r)

/-- The physical chain value starting from a head colour along a list of colours. -/
def physicalChainFrom
    (H G : Matrix (Fin q) (Fin q) ℂ)
    (g : Fin q → ℂ) (head : Fin q) :
    List (Fin q) → ℂ
  | [] => transformedUnary G g head
  | next :: tail =>
      ∑ inner : Fin q,
        physicalChainFrom H G g inner tail *
          physicalTriangle H inner head next

/-- The physical chain is the `q`-scaled spider chain. -/
theorem physicalChainFrom_eq_scaled
    (H G : Matrix (Fin q) (Fin q) ℂ)
    (hunitary : G.conjTranspose * G = 1)
    (hcolumns : ∀ r : Fin q,
      (∑ y : Fin q, G y r) = 1)
    (htriangle : TriangleLaw H G)
    (g : Fin q → ℂ) (tail : List (Fin q)) :
    ∀ head : Fin q,
      physicalChainFrom H G g head tail =
        (BasisPair.ofRegularUnitary G hunitary hcolumns).scaledChainFrom
          (q : ℂ) g head tail := by
  induction tail with
  | nil =>
      intro head
      exact (ofRegularUnitary_spider_singleton
        G hunitary hcolumns g head).symm
  | cons next tail ih =>
      intro head
      simp only [physicalChainFrom,
        BasisPair.scaledChainFrom]
      apply Finset.sum_congr rfl
      intro inner _
      rw [ih inner, htriangle inner head next]
      rfl

/-- Degree zero keeps one isolated transformed unary. All positive
arities use one physical triangle for every output after the first. -/
def physicalChain
    (H G : Matrix (Fin q) (Fin q) ℂ)
    (g : Fin q → ℂ) : List (Fin q) → ℂ
  | [] => ∑ colour : Fin q, transformedUnary G g colour
  | head :: tail => physicalChainFrom H G g head tail

/-- The physical `H` triangle chain equals
`q^(k−1)` times the `G` spider tensor. The zero-arity exponent is zero. -/
theorem physicalChain_eq_pow_spider
    (H G : Matrix (Fin q) (Fin q) ℂ)
    (hunitary : G.conjTranspose * G = 1)
    (hcolumns : ∀ r : Fin q,
      (∑ y : Fin q, G y r) = 1)
    (htriangle : TriangleLaw H G)
    (g : Fin q → ℂ) (outer : List (Fin q)) :
    physicalChain H G g outer =
      (q : ℂ) ^ (outer.length - 1) *
        (BasisPair.ofRegularUnitary G hunitary hcolumns).spider
          g outer := by
  let B := BasisPair.ofRegularUnitary G hunitary hcolumns
  have hchain : physicalChain H G g outer =
      B.scaledChain (q : ℂ) g outer := by
    cases outer with
    | nil => rfl
    | cons head tail =>
        exact physicalChainFrom_eq_scaled
          H G hunitary hcolumns htriangle g tail head
  rw [hchain]
  exact scaledChain_eq_pow_spider B (q : ℂ) g outer

end SymPlGH.ProjectingSpider
