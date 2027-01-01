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
# A pin at the place pair of an old cut selects one term of the cut (Lemma 15.17)

Lemma 15.17 (the copy unit of `(i, j)` acts on the pair as the projection onto `Y_(ij)`; the middle
`R_c = z_c R` at a position pair `c`; the subscript follows the copy), Lemma 13.19 (the images of the points at one
place are orthogonal idempotents, those at two places of different sorts commute).

The old cut of a place pair is `K₀ = Σ_(x, y) a_x b_y ⊗ C_(x, y)`, the right multiplications `a_x`, `b_y` by the images
of the points at the two places, orthogonal idempotents at each place commuting across the places. A pin of the same
place pair, `a_(x₀) b_(y₀)`, keeps the single term `(x₀, y₀)` (`oldCut_pin_select`). So the part of the reader
`Θ = K₀ Z` under the pin lies on the letter block of its own point pair: if `P C_(x₀, y₀) = C_(x₀, y₀)` then `P`
fixes that part, also after a register cut commuting with the images (`oldCut_pinPart_support`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

variable {r W X Y : Type} [Fintype r] [DecidableEq r] [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y]

/-- **A pin of the place pair selects one term of the old cut**: with `a_x a_(x') = [x = x'] a_x`,
`b_y b_(y') = [y = y'] b_y` and `a_x b_y = b_y a_x`, `(a_(x₀) b_(y₀) ⊗ 1) Σ_(x, y) a_x b_y ⊗ C_(x, y) =
a_(x₀) b_(y₀) ⊗ C_(x₀, y₀)`. -/
theorem oldCut_pin_select (a : X → Matrix r r ℂ) (b : Y → Matrix r r ℂ) (C : X × Y → Matrix W W ℂ)
    (ha : ∀ x x', a x * a x' = if x = x' then a x else 0) (hb : ∀ y y', b y * b y' = if y = y' then b y else 0)
    (hab : ∀ x y, a x * b y = b y * a x) (x₀ : X) (y₀ : Y) :
    ((a x₀ * b y₀) ⊗ₖ (1 : Matrix W W ℂ)) * ∑ p : X × Y, (a p.1 * b p.2) ⊗ₖ C p =
      (a x₀ * b y₀) ⊗ₖ C (x₀, y₀) := by
  have hsel : ∀ p : X × Y, a x₀ * b y₀ * (a p.1 * b p.2) = if p = (x₀, y₀) then a x₀ * b y₀ else 0 := by
    intro p
    calc a x₀ * b y₀ * (a p.1 * b p.2) = (a x₀ * a p.1) * (b y₀ * b p.2) := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (b y₀), ← hab p.1 y₀]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [ha, hb]
          by_cases h1 : x₀ = p.1 <;> by_cases h2 : y₀ = p.2
          · subst h1; subst h2; simp
          · have : p ≠ (x₀, y₀) := fun e => h2 (by rw [e])
            simp [h2, this]
          · have : p ≠ (x₀, y₀) := fun e => h1 (by rw [e])
            simp [h1, this]
          · have : p ≠ (x₀, y₀) := fun e => h1 (by rw [e])
            simp [h1, this]
  rw [Matrix.mul_sum]
  simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, hsel]
  rw [Finset.sum_eq_single (x₀, y₀) (fun p _ hp => by simp [hp]) (fun h => absurd (Finset.mem_univ _) h)]
  simp

/-- **The part of the reader under a pin lies on the letter block of its point pair**: for `Θ = K₀ Z` with
`K₀ = Σ_(x, y) a_x b_y ⊗ C_(x, y)`, a register cut `L` commuting with the images, and `P C_(x₀, y₀) = C_(x₀, y₀)`,
`((a_(x₀) b_(y₀) L) ⊗ P) Θ = ((a_(x₀) b_(y₀) L) ⊗ 1) Θ`. -/
theorem oldCut_pinPart_support {Z : Type} (a : X → Matrix r r ℂ) (b : Y → Matrix r r ℂ) (C : X × Y → Matrix W W ℂ)
    (ha : ∀ x x', a x * a x' = if x = x' then a x else 0) (hb : ∀ y y', b y * b y' = if y = y' then b y else 0)
    (hab : ∀ x y, a x * b y = b y * a x) (L : Matrix r r ℂ) (hLa : ∀ x, L * a x = a x * L)
    (hLb : ∀ y, L * b y = b y * L) (x₀ : X) (y₀ : Y) (P : Matrix W W ℂ) (hP : P * C (x₀, y₀) = C (x₀, y₀))
    (Zm : Matrix (r × W) Z ℂ) :
    ((a x₀ * b y₀ * L) ⊗ₖ P) * ((∑ p : X × Y, (a p.1 * b p.2) ⊗ₖ C p) * Zm) =
      ((a x₀ * b y₀ * L) ⊗ₖ (1 : Matrix W W ℂ)) * ((∑ p : X × Y, (a p.1 * b p.2) ⊗ₖ C p) * Zm) := by
  have hLK : ∀ Q : Matrix W W ℂ, ((a x₀ * b y₀ * L) ⊗ₖ Q) * ∑ p : X × Y, (a p.1 * b p.2) ⊗ₖ C p =
      (L ⊗ₖ Q) * (((a x₀ * b y₀) ⊗ₖ (1 : Matrix W W ℂ)) * ∑ p : X × Y, (a p.1 * b p.2) ⊗ₖ C p) := by
    intro Q
    have e : a x₀ * b y₀ * L = L * (a x₀ * b y₀) := by
      rw [Matrix.mul_assoc, ← hLb, ← Matrix.mul_assoc, ← hLa, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, e]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hLK, hLK, oldCut_pin_select a b C ha hb hab x₀ y₀,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hP, Matrix.one_mul]

end SymPlGH.Evaluation.Odd.Record
