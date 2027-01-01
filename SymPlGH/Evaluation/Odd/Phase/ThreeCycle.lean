module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.ZMod.Basic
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
# The three-cycle state F₃

Lemma 15.24, the structural state of three occurrences of one letter:
`F_3 := d² (I ⊗ θ ⊗ I)(Δ ⊗ I) Δ η`, before the parity correction the sum over `i, j, k` of
`E_{ij} ⊗ E_{jk} ⊗ E_{ki}`.

A spin space has the homogeneous basis `ι` with parities `p : ι → ZMod 2`. The graded
tensor product of three homogeneous operators `A, B, C` of degrees `dB, dC` acts on
`e_x ⊗ e_y ⊗ e_z` with the Koszul sign `(-1)^(dB |x| + dC (|x| + |y|))`. With the parity
`θ` on the middle factor (`θ(E_{jk}) = (-1)^(|j|+|k|) E_{jk}`), the sum is the graded
cyclic shift `e_x ⊗ e_y ⊗ e_z ↦ (-1)^(|z|(|x|+|y|)) e_z ⊗ e_x ⊗ e_y`
(`threeCycle_eq_shift`), so `F_3` permutes three copies of `S` cyclically, with the grading sign.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Phase

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → ZMod 2)

/-- The sign `(-1)^b` of a bit. -/
def bitSign (b : ZMod 2) : ℂ := if b = 0 then 1 else -1

/-- The bit sign is additive to multiplicative. -/
theorem bitSign_add (a b : ZMod 2) : bitSign (a + b) = bitSign a * bitSign b := by
  have hcases (t : ZMod 2) : t = 0 ∨ t = 1 := by
    fin_cases t
    · exact Or.inl rfl
    · exact Or.inr rfl
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl <;> simp [bitSign, h]

/-- The bit sign is nonzero. -/
@[simp] theorem bitSign_ne_zero (b : ZMod 2) : bitSign b ≠ 0 := by
  unfold bitSign
  split_ifs <;> norm_num

/-- The graded tensor product of three operators on three copies of the spin space, with
`B, C` homogeneous of degrees `dB, dC`: the Koszul sign of moving `B` past the first input
and `C` past the first two. -/
def gradedTriple (A B C : Matrix ι ι ℂ) (dB dC : ZMod 2) :
    Matrix (ι × ι × ι) (ι × ι × ι) ℂ :=
  Matrix.of fun o i =>
    bitSign (dB * p i.1 + dC * (p i.1 + p i.2.1)) * (A o.1 i.1 * B o.2.1 i.2.1 * C o.2.2 i.2.2)

/-- The matrix unit `E_{ab}`. -/
def unit (a b : ι) : Matrix ι ι ℂ := Matrix.single a b 1

/-- The three-cycle state `(I ⊗ θ ⊗ I) ∑_{i,j,k} E_{ij} ⊗ E_{jk} ⊗ E_{ki}` acting in the
graded tensor product (Section 15); `E_{ij}` has degree `|i| + |j|`. -/
def threeCycle : Matrix (ι × ι × ι) (ι × ι × ι) ℂ :=
  ∑ i, ∑ j, ∑ k, bitSign (p j + p k) •
    gradedTriple p (unit i j) (unit j k) (unit k i) (p j + p k) (p k + p i)

end SymPlGH.Evaluation.Odd.Phase
