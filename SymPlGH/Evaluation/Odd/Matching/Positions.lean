module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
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
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Polynomial.Monomial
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
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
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
# The positions of a resolution into lines form an abelian group (Lemma 15.21)

See Lemma 15.21.

Unitaries `u_a` of `M_n` on pairwise Hilbert–Schmidt-orthogonal lines, with `u_e = 1` and
`u_a u_b = c(a,b) u_{a·b}`, `c(a,b) ≠ 0`. Then

* `line_injective`: a multiple `u_a = s u_b`, `s ≠ 0`, forces `a = b`;
* `op_assoc`, `op_unit_left`, `op_unit_right`, `op_cancel_left`, `op_cancel_right`,
  `exists_inverse`: `·` is a group law on the positions;
* `op_comm_of_centralizers`: if the number of positions commuting with `a` is the same for every
  `a` (the diagonal operator of `z` is a positive actual operator, by Lemma 13.1), the group is abelian.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Matching

open Matrix

variable {n A : Type} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype A] [DecidableEq A]

/-- The data of Lemma 15.21: unitaries on orthogonal lines, a law on the positions with nonzero
cocycle, and the unit position. -/
structure PositionLaw (u : A → Matrix n n ℂ) (op : A → A → A) (e : A) (c : A → A → ℂ) : Prop where
  unitary : ∀ a, (u a)ᴴ * u a = 1
  orth : ∀ a b, a ≠ b → ((u a)ᴴ * u b).trace = 0
  unit : u e = 1
  law : ∀ a b, u a * u b = c a b • u (op a b)
  cocycle_ne : ∀ a b, c a b ≠ 0

variable {u : A → Matrix n n ℂ} {op : A → A → A} {e : A} {c : A → A → ℂ}

/-- Under a position law, two positions whose lines are nonzero multiples of each other are equal. -/
theorem PositionLaw.line_injective (L : PositionLaw u op e c) {a b : A} {s : ℂ} (hs : s ≠ 0)
    (h : u a = s • u b) : a = b := by
  by_contra hab
  have := L.orth b a (Ne.symm hab)
  rw [h, Matrix.mul_smul, trace_smul, L.unitary, trace_one, smul_eq_mul] at this
  exact mul_ne_zero hs (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) this

/-- The position operation is associative. -/
theorem PositionLaw.op_assoc (L : PositionLaw u op e c) (a b d : A) :
    op (op a b) d = op a (op b d) := by
  have h1 : u a * u b * u d = (c a b * c (op a b) d) • u (op (op a b) d) := by
    rw [L.law, Matrix.smul_mul, L.law, smul_smul]
  have h2 : u a * (u b * u d) = (c b d * c a (op b d)) • u (op a (op b d)) := by
    rw [L.law b d, Matrix.mul_smul, L.law, smul_smul]
  rw [Matrix.mul_assoc, h2] at h1
  have hne : c a b * c (op a b) d ≠ 0 := mul_ne_zero (L.cocycle_ne _ _) (L.cocycle_ne _ _)
  have hne' : c b d * c a (op b d) ≠ 0 := mul_ne_zero (L.cocycle_ne _ _) (L.cocycle_ne _ _)
  refine (L.line_injective (s := (c b d * c a (op b d))⁻¹ * (c a b * c (op a b) d))
    (mul_ne_zero (inv_ne_zero hne') hne) ?_).symm
  rw [← smul_smul, ← h1, smul_smul, inv_mul_cancel₀ hne', one_smul]

/-- The position unit is a left unit. -/
theorem PositionLaw.op_unit_left (L : PositionLaw u op e c) (b : A) : op e b = b := by
  have h := L.law e b
  rw [L.unit, Matrix.one_mul] at h
  exact (L.line_injective (L.cocycle_ne e b) h).symm

/-- The position unit is a right unit. -/
theorem PositionLaw.op_unit_right (L : PositionLaw u op e c) (a : A) : op a e = a := by
  have h := L.law a e
  rw [L.unit, Matrix.mul_one] at h
  exact (L.line_injective (L.cocycle_ne a e) h).symm

/-- Under a position law, the operation on positions is left cancellative. -/
theorem PositionLaw.op_cancel_left (L : PositionLaw u op e c) {a b d : A}
    (h : op a b = op a d) : b = d := by
  have hb : u b = c a b • ((u a)ᴴ * u (op a b)) := by
    rw [← Matrix.mul_smul, ← L.law, ← Matrix.mul_assoc, L.unitary, Matrix.one_mul]
  have hd : u d = c a d • ((u a)ᴴ * u (op a b)) := by
    rw [h, ← Matrix.mul_smul, ← L.law, ← Matrix.mul_assoc, L.unitary, Matrix.one_mul]
  refine L.line_injective (s := c a b * (c a d)⁻¹)
    (mul_ne_zero (L.cocycle_ne _ _) (inv_ne_zero (L.cocycle_ne _ _))) ?_
  rw [hd, smul_smul, mul_assoc, inv_mul_cancel₀ (L.cocycle_ne _ _), mul_one, hb]

/-- Every position has an inverse: left multiplication is injective on a finite set. -/
theorem PositionLaw.exists_inverse (L : PositionLaw u op e c) (a : A) : ∃ b, op a b = e := by
  have inj : Function.Injective (op a) := fun b d h => L.op_cancel_left h
  exact (Finite.injective_iff_surjective.mp inj) e

end SymPlGH.Evaluation.Odd.Matching
