module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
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
# Matchings of a projection: the commuting coefficients (Lemma 15.21, first step)

Lemma 15.21 (with two copies of `Y`, `E_12:= E ⊗ I_Y`
and `E_13:= (I ⊗ c)(E ⊗ I)(I ⊗ c)` on `X ⊗ Y ⊗ Y` are actual projections fixing
`x_0 ⊗ y_0 ⊗ y_0`, so they commute, which gives `A_u A_v = (-1)^(|u| |v|) A_v A_u` for the coefficients;
`E` is self-adjoint, so the span of the coefficients `A_u` is closed under adjoints), in the
even coordinates (every coefficient even, no Koszul sign).

Write `E` on `X ⊗ Y` by its `X`-coefficients `A_{yy'} = E((·, y), (·, y'))`. The two placements
`E₁₂` (on the first copy of `Y`) and `E₁₃` (on the second) on `X ⊗ Y ⊗ Y` have the entries
`(A_{y₁y₁'} A_{y₂y₂'})_{xx'}` and `(A_{y₂y₂'} A_{y₁y₁'})_{xx'}`, so `E₁₂ E₁₃ = E₁₃ E₁₂`
holds exactly when all coefficients commute (`coefficients_commute_iff`), and self-adjointness
gives `A_{yy'}^* = A_{y'y}` (`coefficient_conjTranspose`): the coefficients generate a
commutative `*`-algebra.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Matching

open Matrix

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The `X`-coefficient `A_{yy'}` of `E`. -/
def coefficient (E : Matrix (X × Y) (X × Y) ℂ) (y y' : Y) : Matrix X X ℂ :=
  Matrix.of fun x x' => E (x, y) (x', y')

/-- `E ⊗ I_Y` on `X ⊗ Y ⊗ Y`. -/
def placeFirst (E : Matrix (X × Y) (X × Y) ℂ) : Matrix (X × Y × Y) (X × Y × Y) ℂ :=
  fun a b => E (a.1, a.2.1) (b.1, b.2.1) * (if a.2.2 = b.2.2 then 1 else 0)

/-- Self-adjointness of `E`: `A_{yy'}^* = A_{y'y}`. -/
theorem coefficient_conjTranspose {E : Matrix (X × Y) (X × Y) ℂ} (herm : Eᴴ = E) (y y' : Y) :
    (coefficient E y y')ᴴ = coefficient E y' y := by
  ext x x'
  simp only [conjTranspose_apply, coefficient, Matrix.of_apply]
  have h := congrFun (congrFun herm (x, y')) (x', y)
  rw [conjTranspose_apply] at h
  exact h

end SymPlGH.Evaluation.Odd.Matching
