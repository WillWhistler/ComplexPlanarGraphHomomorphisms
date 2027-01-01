module

public import SymPlGH.Evaluation.Odd.Structure.PositionsBlocks
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Batteries.Data.List.Count
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.RingTheory.Finiteness.Bilinear
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-!
# The rank fraction of a point projection (Section 15)

Section 15: the contraction on `M_n` is
`n^{-1} ∑_{i,j} E_{ij} z E_{ji} = (rank z / n) 1`, so `z` is full of rank fraction
`1/h` in **every** representation of `N_0`.

`rank_eq_of_contraction`: if a projection `z` of `M_n` has contraction
`n^{-1} ∑ E_{ij} z E_{ji} = h^{-1} 1` (the identity `m_{N_0}(r_z ⊗ 1)m_{N_0}^* = h^{-1} 1` read in a
block of size `n`), then `rank z = n / h`, i.e. `h · rank z = n`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Positions

open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The rank of an idempotent matrix is its trace. -/
theorem finrank_range_eq_trace {z : Matrix n n ℂ} (idem : z * z = z) :
    (Module.finrank ℂ (LinearMap.range (Matrix.toLin' z)) : ℂ) = trace z := by
  have hIdem : IsIdempotentElem (Matrix.toLin' z) := by
    change Matrix.toLin' z * Matrix.toLin' z = Matrix.toLin' z
    rw [Module.End.mul_eq_comp,← Matrix.toLin'_mul,idem]
  have := ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hIdem).trace
  rw [← this,LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ n),LinearMap.toMatrix_eq_toMatrix',
    LinearMap.toMatrix'_toLin']

end SymPlGH.Evaluation.Odd.Positions
