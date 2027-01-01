module

public import SymPlGH.Statement.CoordinateBoundArithmetic
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Tactic
public import Mathlib.Algebra.Group.Subsemigroup.Operations
public import Mathlib.Algebra.Group.ULift
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Data.Fintype.Order
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Order.Interval.Set.OrderIso

/-!
# Shared height bounds for a product of linear field polynomials

Lagrange interpolation forms products of `X - C x` for input-dependent
nodes `x`. Every coefficient of every prefix product uses the same
positive coordinate denominator. The numerator bound grows by one
input-dependent factor per node, so its binary length is additive over
the node list.
-/

@[expose] public section

namespace SymPlGH.Statement

open scoped Classical
open Polynomial

/-- The factor by which one input node enlarges the shared coordinate
denominator of every polynomial coefficient. -/
noncomputable def Presentation.linearFactorDenominator {d : ℕ}
    (P : Presentation d) (x : P.K) : ℕ :=
  commonDenominator (P.coordinateValues x) *
    commonDenominator P.structureValues

/-- The corresponding numerator-growth factor. Its first term pays for
shifting an old coefficient; the second pays for multiplication by the
new node. -/
noncomputable def Presentation.linearFactorNumerator {d : ℕ}
    (P : Presentation d) (x : P.K) : ℕ :=
  P.linearFactorDenominator x +
    P.dimension * P.dimension *
      commonNumeratorBound (P.coordinateValues x) *
      commonNumeratorBound P.structureValues

/-- The linear factor denominator is positive. -/
theorem Presentation.linearFactorDenominator_pos {d : ℕ}
    (P : Presentation d) (x : P.K) :
    0 < P.linearFactorDenominator x := by
  unfold Presentation.linearFactorDenominator
  exact Nat.mul_pos
    (commonDenominator_pos (P.coordinateValues x))
    (commonDenominator_pos P.structureValues)

/-- The polynomial whose roots are the supplied list of field nodes. -/
noncomputable def Presentation.linearFactorProduct {d : ℕ}
    (P : Presentation d) (nodes : List P.K) : P.K[X] :=
  (nodes.map fun x => X - C x).prod

/-- The polynomial has no coefficients above the number of supplied
linear factors. -/
theorem Presentation.linearFactorProduct_natDegree_le {d : ℕ}
    (P : Presentation d) (nodes : List P.K) :
    (P.linearFactorProduct nodes).natDegree ≤ nodes.length := by
  induction nodes with
  | nil => simp [Presentation.linearFactorProduct]
  | cons x xs ih =>
      have hmul :
          ((X - C x) * P.linearFactorProduct xs).natDegree ≤
            (X - C x).natDegree +
              (P.linearFactorProduct xs).natDegree :=
        Polynomial.natDegree_mul_le
      have hlinear := Polynomial.natDegree_X_sub_C_le x
      change ((X - C x) * P.linearFactorProduct xs).natDegree ≤
        xs.length + 1
      omega

/-- The product of linear factors has no coefficients beyond its degree. -/
theorem Presentation.linearFactorProduct_coeff_eq_zero {d : ℕ}
    (P : Presentation d) (nodes : List P.K) (k : ℕ)
    (hk : nodes.length < k) :
    (P.linearFactorProduct nodes).coeff k = 0 := by
  exact Polynomial.coeff_eq_zero_of_natDegree_lt
    ((P.linearFactorProduct_natDegree_le nodes).trans_lt hk)

end SymPlGH.Statement
