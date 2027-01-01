module

public import SymPlGH.Core.Boolean.BooleanAlternatingPair
public import SymPlGH.Core.Boolean.BooleanQuadraticRefinement
public import Mathlib.Tactic.Ring

/-!
# One exact Boolean symplectic pivot

A pivot `B(u,v)=1` removes the components of a vector on `u,v`.
The residual matrix entry and the residual quadratic coefficient have
explicit five-bit and four-bit formulas. These identities justify one
step of a matrix implementation; selecting and iterating pivots is a
separate algorithmic obligation.
-/

@[expose] public section

namespace SymPlGH.Core

open LinearMap (BilinForm)

/-- The `𝔽₂` value of a Boolean bit. -/
def boolToF2 (bit : Bool) : ZMod 2 :=
  if bit then 1 else 0

/-- `false` maps to `0` in `ZMod 2`. -/
@[simp] theorem boolToF2_false : boolToF2 false = 0 := rfl
/-- `true` maps to `1`. -/
@[simp] theorem boolToF2_true : boolToF2 true = 1 := rfl

/-- The `ZMod 2` value of an XOR is the sum of the values. -/
@[simp] theorem boolToF2_xor (left right : Bool) :
    boolToF2 (left.xor right) =
      boolToF2 left + boolToF2 right := by
  cases left <;> cases right <;> decide

/-- Conjunction maps to multiplication in `ZMod 2`. -/
@[simp] theorem boolToF2_and (left right : Bool) :
    boolToF2 (left && right) =
      boolToF2 left * boolToF2 right := by
  cases left <;> cases right <;> decide

/-- The matrix entry after removing one hyperbolic pivot pair.
`a_iq` and `a_ip` are the two coefficients of the new basis vector
at row `i`; `a_pj` and `a_qj` are the corresponding column values. -/
def booleanPivotEntry
    (aij aiq apj aip aqj : Bool) : Bool :=
  (aij.xor (aiq && apj)).xor (aip && aqj)

/-- Read in `ZMod 2`, the Boolean pivot entry is `a_ij + a_iq a_pj + a_ip a_qj`. -/
@[simp] theorem boolToF2_pivotEntry
    (aij aiq apj aip aqj : Bool) :
    boolToF2 (booleanPivotEntry aij aiq apj aip aqj) =
      boolToF2 aij +
        boolToF2 aiq * boolToF2 apj +
        boolToF2 aip * boolToF2 aqj := by
  simp [booleanPivotEntry, add_assoc]

/-- The quadratic value on a residual basis vector after a pivot. -/
def booleanPivotQuadratic
    (qi qp qq aiq aip : Bool) : Bool :=
  ((qi.xor (aiq && qp)).xor (aip && qq)).xor
    (aiq && aip)

/-- In `ZMod 2`, the Boolean pivot quadratic is `qi + aiq * qp + aip * qq + aiq * aip`. -/
@[simp] theorem boolToF2_pivotQuadratic
    (qi qp qq aiq aip : Bool) :
    boolToF2 (booleanPivotQuadratic qi qp qq aiq aip) =
      boolToF2 qi +
        boolToF2 aiq * boolToF2 qp +
        boolToF2 aip * boolToF2 qq +
        boolToF2 aiq * boolToF2 aip := by
  simp [booleanPivotQuadratic, add_assoc]

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

end SymPlGH.Core
