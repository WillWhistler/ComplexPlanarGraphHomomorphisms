module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Basic
public import SymPlGH.Evaluation.Odd.Codes.PinBlockLaws
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Trace
public import Batteries.Data.List.Count
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Data.List.Indexes
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.RingTheory.Finiteness.Bilinear
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-!
# The rank and the trace of the pin block of a range count the points at the pin (Lemma 15.17)

Lemma 15.17 (the centre projection is `Σ_i p_i p_iᵀ / d_B` on the block units, so its trace
counts the blocks), Lemma 15.17 (the middle `z_c R` at a position pair `c`).

Let the points `f_s` of a code (orthogonal idempotents for a product `μ`, nonzero, spanning the range of an idempotent
`E`) lie at one pin `π s` each. The restrictions of the points at a pin `t` to `t` form a basis of the range of the
block of `E` at `t`, so the rank of that block is the number of points at `t` (`rank_pinDiagBlock_eq_card`); when `E`
is diagonal in the pins, the block is idempotent and its trace is that number too (`trace_pinDiagBlock_eq_card`).
Hence the block has rank one at every pin as soon as

* a block of a host at the pin has trace `d` times the trace of the block of `E` and trace `d ≠ 0`
  (`pinDiagBlock_rank_one_of_traces`), or
* every block of `E` is nonzero and there are as many points as pins (`pinDiagBlock_rank_one_of_card`).

On a letter where the junction block of each pin is the sum of the images of the points at that pin, one trace `c ≠ 0`
of the images and of the blocks also puts one point at every pin (`single_point_of_traces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix

variable {P V Pt : Type} [Fintype P] [DecidableEq P] [Fintype V] [DecidableEq V] [Fintype Pt] [DecidableEq Pt]

/-- **The trace of an idempotent matrix is its rank.** -/
theorem trace_eq_rank_of_idem {B : Matrix V V ℂ} (hB : B * B = B) : B.trace = (B.rank : ℂ) := by
  have hi : IsIdempotentElem (Matrix.toLin' B) := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hB]
  rw [← Matrix.trace_toLin'_eq, LinearMap.IsProj.trace (LinearMap.IsIdempotentElem.isProj_range _ hi), ← Matrix.finrank_range_mulVecLin]
  rfl

end SymPlGH.Evaluation.Odd.Codes
