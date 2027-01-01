module

public import SymPlGH.Problem.Finite.FiniteGroupFaceGaugeGateTemplates
public import SymPlGH.Problem.Nonplanar.NonplanarCSPPowerEncoding
public import Mathlib.Tactic

/-!
# Face, equality and pin rows of the fixed face-gauge CSP language

The signed gate table is one part of the counting translation. The
vertex face weights, boundary equalities and root identity pin must
also be the literal weights read by the official checked CSP code.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open scoped Classical

variable {G R : Type} {d n variableCount : ℕ}
    [Group G] [Zero R] [One R]

/-- Binary equality with two ordered variable indices. -/
def faceGaugeEqualityRawRow
    (n : ℕ) (left right : Fin variableCount) : RawConstraint where
  label := (faceGaugeEqualityLabel n).val
  scope :=
    (List.ofFn (fun port : Fin 2 =>
      if port = 0 then left else right)).map Fin.val

/-- The equality row has scope the two variables. -/
@[simp] theorem faceGaugeEqualityRawRow_scope
    (left right : Fin variableCount) :
    (faceGaugeEqualityRawRow n left right).scope =
      [left.val, right.val] := by
  simp [faceGaugeEqualityRawRow, List.ofFn_succ]

/-- Unary pin to the identity group state. -/
def faceGaugeIdentityPinRawRow
    (n : ℕ) (root : Fin variableCount) : RawConstraint where
  label := (faceGaugeIdentityPinLabel n).val
  scope := (List.ofFn (fun _ : Fin 1 => root)).map Fin.val

/-- The identity pin row has scope the root. -/
@[simp] theorem faceGaugeIdentityPinRawRow_scope
    (root : Fin variableCount) :
    (faceGaugeIdentityPinRawRow n root).scope =
      [root.val] := by
  simp [faceGaugeIdentityPinRawRow]

end SymPlGH.Problem.CSP
