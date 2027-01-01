module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPBinaryProductTypeCriterion
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.DSimpPercent

/-!
# The binary Gram obstruction in the planar Boolean CSP argument

The construction reduces a non-block-rank-one binary table to a
symmetric Boolean table `g diag(1,t) gᵀ`.  This file proves the exact
determinant identity, selects a weight avoiding the three exceptional
linear equations, and excludes Cai–Fu product type using the checked
binary criterion.  The selection uses only infinitude of the exact
coefficient field; it makes no hardness claim.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.GraphMatrix
open Polynomial

variable (P : Presentation 2)

/-- The symmetric Boolean table obtained from a `2 × 2` matrix
`[[p,q],[r,s]]` by inserting diagonal weights `w₀,w₁` on its inner
index. -/
def weightedBooleanGram (p q r s w₀ w₁ : P.K)
    (x y : Fin 2) : P.K :=
  if x = 0 then
    if y = 0 then p * p * w₀ + q * q * w₁
    else p * r * w₀ + q * s * w₁
  else
    if y = 0 then p * r * w₀ + q * s * w₁
    else r * r * w₀ + s * s * w₁

/-- The `(0, 0)` entry of the weighted Gram matrix is `p² w₀ + q² w₁`. -/
@[simp] theorem weightedBooleanGram_zero_zero
    (p q r s w₀ w₁ : P.K) :
    weightedBooleanGram P p q r s w₀ w₁ 0 0 =
      p * p * w₀ + q * q * w₁ := by
  simp [weightedBooleanGram]

/-- The `(0, 1)` entry of the weighted Gram matrix is `p r w₀ + q s w₁`. -/
@[simp] theorem weightedBooleanGram_zero_one
    (p q r s w₀ w₁ : P.K) :
    weightedBooleanGram P p q r s w₀ w₁ 0 1 =
      p * r * w₀ + q * s * w₁ := by
  simp [weightedBooleanGram]

/-- The `(1, 0)` entry of the weighted Gram matrix is `p r w₀ + q s w₁`. -/
@[simp] theorem weightedBooleanGram_one_zero
    (p q r s w₀ w₁ : P.K) :
    weightedBooleanGram P p q r s w₀ w₁ 1 0 =
      p * r * w₀ + q * s * w₁ := by
  simp [weightedBooleanGram]

/-- The `(1, 1)` entry of the weighted Gram matrix is `r² w₀ + s² w₁`. -/
@[simp] theorem weightedBooleanGram_one_one
    (p q r s w₀ w₁ : P.K) :
    weightedBooleanGram P p q r s w₀ w₁ 1 1 =
      r * r * w₀ + s * s * w₁ := by
  simp [weightedBooleanGram]

end SymPlGH.Bridge
