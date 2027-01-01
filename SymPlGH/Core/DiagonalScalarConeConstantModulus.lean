module

public import SymPlGH.Core.MonoidCoordinateClosure
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import SymPlGH.Core.TorsionFreeCharacterLattice
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Normed.Ring.Finite
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Algebra.Algebra.Subalgebra.Pointwise
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Asymptotics.Prod
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.CategoryTheory.Category.GaloisConnection
public import Mathlib.CategoryTheory.Limits.Constructions.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.RingTheory.ChainOfDivisors
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Order.AtTopBotIxx

/-!
# Constant modulus from finite projective characters

Finite-order coordinate ratios have complex absolute value one. Any
complex embedding of the exact field therefore assigns equal modulus
to all coordinates of an invertible scalar-cone point when its
projective character lattice is finite.
-/

@[expose] public section

namespace SymPlGH

/-- A complex root-of-unity ratio has equal numerator and denominator
moduli. -/
theorem complex_norm_eq_of_ratio_finiteOrder
    (a b : ℂ) (hb : b ≠ 0)
    (h : IsOfFinOrder (a / b)) : ‖a‖ = ‖b‖ := by
  have hnorm := h.norm_eq_one
  rw [norm_div] at hnorm
  have hbnorm : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  exact (div_eq_one_iff_eq hbnorm).mp hnorm

/-- The equal-modulus conclusion transports through any exact
embedding into the complex numbers. -/
theorem embedded_norm_eq_of_ratio_finiteOrder
    {K : Type*} [Field K] (φ : K →+* ℂ)
    (a b : K) (hb : φ b ≠ 0)
    (h : IsOfFinOrder (a / b)) : ‖φ a‖ = ‖φ b‖ := by
  apply complex_norm_eq_of_ratio_finiteOrder (φ a) (φ b) hb
  have hmap := φ.toMonoidHom.isOfFinOrder h
  change IsOfFinOrder (φ (a / b)) at hmap
  rw [map_div₀] at hmap
  exact hmap

variable {C K T : Type} [Fintype C] [DecidableEq C]
  [Field K] [CharZero K]

end SymPlGH
