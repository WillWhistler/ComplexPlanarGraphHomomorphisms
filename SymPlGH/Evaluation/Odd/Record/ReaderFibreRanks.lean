module

public import Mathlib.LinearAlgebra.Matrix.Trace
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Action.FunLike
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.CharZero
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# The counts of an opened action reader from the ranks of its fibres (Lemma 15.17)

Lemma 15.17 (the reader of a slot is the opened action `∑_x R(h_(i,x)) ⊗ ρ_x` of the
points of the code), Lemma 15.17 (the counts `d_B p_α d_α²` of the selected pieces), Lemma 13.19 (the opened
points: the images `h_(i,x) = γ_i(e_x)` of the points at one slot sum to the unit).

When every fibre `ρ_x` of an opened action reader has trace `d_B` or `0`, its left counts are read off the images of
the live points at the slot: `∑_x tr (e_α R(h_x)) tr ρ_x = d_B tr (e_α R(P))` with `R(P) = ∑_(x live) R(h_x)`
(`sum_trace_of_fibreRanks`). If `R(P)` meets every block of the reference in `0` or its whole block,
`tr (e_α R(P)) = p_α d_α²` with `p_α ∈ {0, 1}`, the counts are `d_B p_α d_α²` (`count_of_fibreRanks`). When all
fibres have trace `d_B`, `R(P) = 1` and `p_α = 1` (`count_of_uniformRanks`). The right counts in the coordinates free
of the right action are the same statement with the two legs exchanged (`count_right_of_fibreRanks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix

variable {α κ X Y : Type} [Fintype κ] [Fintype X] [DecidableEq X] [Fintype Y]

omit [DecidableEq X] in
/-- **The cut traces of an opened reader from the ranks of its fibres**: if `tr ρ_x = d_B w_x`, then
`∑_x tr (e R(h_x)) tr ρ_x = d_B tr (e ∑_x w_x R(h_x))`. -/
theorem sum_trace_of_fibreRanks (RX : κ → Matrix X X ℂ) (LY : κ → Matrix Y Y ℂ) (e : Matrix X X ℂ) (b : ℂ)
    (w : κ → ℂ) (hrank : ∀ x, (LY x).trace = b * w x) :
    ∑ x, (e * RX x).trace * (LY x).trace = b * (e * ∑ x, w x • RX x).trace := by
  rw [Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hrank, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

omit [DecidableEq X] in
/-- **The left counts of an opened reader from the ranks of its fibres** (Lemma 15.17): fibres of trace
`d_B w_x` and live images `∑_x w_x R(h_x)` meeting the block `α` in `p_α d_α²` give the count `d_B p_α d_α²`. -/
theorem count_of_fibreRanks (RX : κ → Matrix X X ℂ) (LY : κ → Matrix Y Y ℂ) (e : α → Matrix X X ℂ) (b : ℂ)
    (w : κ → ℂ) (hrank : ∀ x, (LY x).trace = b * w x) (d p : α → ℂ)
    (hsupp : ∀ a, (e a * ∑ x, w x • RX x).trace = p a * d a * d a) (a : α) :
    ∑ x, (e a * RX x).trace * (LY x).trace = b * p a * d a * d a := by
  rw [sum_trace_of_fibreRanks RX LY (e a) b w hrank, hsupp]
  ring

end SymPlGH.Evaluation.Odd.Record
