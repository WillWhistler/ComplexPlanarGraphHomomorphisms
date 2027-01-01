module

public import SymPlGH.Evaluation.Ordinary.Record.EdgeAntiBlock

/-!
# The edge exchanges the two sides of an odd wire, with the signed right action

The edge lemma of the section on a nonzero moment at an odd degree, with the intertwining relation
written for the right action in signed coordinates. In coordinates where the passage is the signed
exchange, the right action of a homogeneous element `x` of degree `|x|` on a graded module letter is
the right multiplication by `x` after the parity operator to the power `|x|`
(`signedRightAct`, `R_x Γ^|x|`). It reverses products with the sign of the signed exchange:
`R_(x y) Γ^(|x|+|y|) = (-1)^(|x||y|) (R_y Γ^|y|) (R_x Γ^|x|)` (`signedRightAct_mul`).

* `edge_reverses_products_signed`: if the edge `E`, preceded by the signed right action of `x`,
  of `y` and of `x y`, is the left action of `φ(x)`, `φ(y)`, `φ(x y)` followed by `E`, at a row
  label at which the left action is faithful, then `φ(x y) = (-1)^(|x||y|) φ(y) φ(x)`;
* `edge_unit_signed`: the edge carries the unit to the unit.

The relation of the library form `edge_anti` places the parity operator between the left action
and the edge instead; the two forms agree when the edge is even.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMoment

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Algebra.Super (gradingOp)
open scoped Matrix Kronecker

namespace RegularFibre

open SymPlGH.Evaluation.Ordinary.RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab]
  (R : SymPlGH.Evaluation.Ordinary.RegularFibre F Lab)
  {N Y : Word L} (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N) (Pr : F.homSpan Y Y)
  (act : F.homSpan (.tensor N Y) Y)
  (hact : act.1 * (μ.1 ⊗ₖ (1 : Mat F.dim Y Y)) =
    act.1 * ((1 : Mat F.dim N N) ⊗ₖ act.1) * ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim Y)))
  (hηP : act.1 * (η.1 ⊗ₖ (1 : Mat F.dim Y Y)) = Pr.1 * ofEquiv (Equiv.uniqueProd (Index F.dim Y) Unit))
  (ν : F.homSpan (.tensor Y N) Y)
  (hν : ν.1 * ((1 : Mat F.dim Y Y) ⊗ₖ μ.1) =
    ν.1 * (ν.1 ⊗ₖ (1 : Mat F.dim N N)) * (ofEquiv (Equiv.prodAssoc (Index F.dim Y) (Index F.dim N) (Index F.dim N)))ᴴ)
  (hηPν : ν.1 * ((1 : Mat F.dim Y Y) ⊗ₖ η.1) = Pr.1 * ofEquiv (Equiv.prodUnique (Index F.dim Y) Unit))
  (par : ∀ W a b, R.Idx W a b → ZMod 2)
  (hparMap : ∀ {X Y : Word L} (f : F.homSpan X Y) (a b : Lab),
    R.map f a b * gradingOp (par X a b) = gradingOp (par Y a b) * R.map f a b)
  (hparJ : ∀ (X Y : Word L) (a c b : Lab) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ) (s t : ℂ),
    gradingOp (par X a b) *ᵥ x = s • x → gradingOp (par Y b c) *ᵥ y = t • y →
      gradingOp (par (.tensor X Y) a c) *ᵥ (R.J X Y a c *ᵥ relTensorVec b x y) =
        (s * t) • (R.J X Y a c *ᵥ relTensorVec b x y))
  (E : ∀ a c : Lab, Matrix (R.Idx Y a c) (R.Idx Y a c) ℂ) (κ : Lab → Lab → ℂ) (hκ : ∀ a c, κ a c ≠ 0)
  (hEE : ∀ a c, E a c * (E a c)ᴴ = κ a c • R.map Pr a c)
  (hPE : ∀ a c, R.map Pr a c * E a c = E a c) (hEP : ∀ a c, E a c * R.map Pr a c = E a c)

/-- **The right action in signed coordinates** of an element of degree `b`: the right
multiplication after the parity operator to the power `b`. -/
abbrev signedRightAct {c : Lab} (x : R.Idx N c c → ℂ) (b : Bool) (a : Lab) :
    Matrix (R.Idx Y a c) (R.Idx Y a c) ℂ :=
  R.rightMulMat ν x a * R.gradPow par b a c

include hparMap hparJ in
/-- Right multiplication by a homogeneous element past the parity operator. -/
theorem rightMulMat_gradPow_swap (b b' : Bool) {c : Lab} (x : R.Idx N c c → ℂ)
    (hx : gradingOp (par N c c) *ᵥ x = if b' then -x else x) (a : Lab) :
    R.rightMulMat ν x a * R.gradPow par b a c =
      (if b && b' then -1 else 1 : ℂ) • (R.gradPow (Y := Y) par b a c * R.rightMulMat ν x a) := by
  rw [R.gradPow_rightMulMat ν par hparMap hparJ b b' x hx a, smul_smul]
  split_ifs <;> simp

include hν hparMap hparJ in
/-- **The signed right action reverses products with the sign of the signed exchange**:
`R_(x y) Γ^(|x|+|y|) = (-1)^(|x||y|) (R_y Γ^|y|) (R_x Γ^|x|)`. -/
theorem signedRightAct_mul {c : Lab} (x y : R.Idx N c c → ℂ) (bx by' : Bool)
    (hx : gradingOp (par N c c) *ᵥ x = if bx then -x else x) (a : Lab) :
    signedRightAct R ν par (R.leftMul μ x c y) (xor bx by') a =
      (if by' && bx then -1 else 1 : ℂ) •
        (signedRightAct R ν par y by' a * signedRightAct (Y := Y) R ν par x bx a) := by
  simp only [signedRightAct]
  have hm : R.rightMulMat ν y a * R.rightMulMat ν x a = R.rightMulMat ν (R.leftMul μ x c y) a :=
    R.rightMulMat_act_mul μ ν hν y x a
  have hg : R.gradPow (Y := Y) par by' a c * R.gradPow par bx a c = R.gradPow par (xor bx by') a c := by
    rw [R.gradPow_mul par by' bx, Bool.xor_comm]
  have hs := rightMulMat_gradPow_swap R ν par hparMap hparJ by' bx x hx a
  rw [← hm, ← hg]
  calc R.rightMulMat ν y a * R.rightMulMat ν x a * (R.gradPow par by' a c * R.gradPow par bx a c)
      = R.rightMulMat ν y a * (R.rightMulMat ν x a * R.gradPow par by' a c) * R.gradPow par bx a c := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hs, Matrix.mul_smul, Matrix.smul_mul]
        simp only [Matrix.mul_assoc]

section Rows

variable (hfaith : ∀ a (w : R.Idx N a a → ℂ), (∀ c, R.leftMulMat act w c * R.map Pr a c = 0) → w = 0)

include hact hν hparMap hparJ hκ hEE hfaith in
/-- **The edge reverses products, with the signed right action** (the edge lemma as printed): if
the edge `E`, preceded by the signed right action of `X`, of `Y` and of the product `W = X Y`, is
the left action of `vX`, `vY`, `vW` followed by `E`, at a row label `a` at which the left action is
faithful, and `X` is homogeneous of degree `bx`, then `vW = (-1)^(bx by) vY vX`. -/
theorem edge_reverses_products_signed (a : Lab) (X Y' W : ∀ c, R.Idx N c c → ℂ) (bx by' : Bool)
    (vX vY vW : R.Idx N a a → ℂ)
    (hW : ∀ c, W c = R.leftMul μ (X c) c (Y' c))
    (hpX : ∀ c, gradingOp (par N c c) *ᵥ X c = if bx then -X c else X c)
    (hlX : ∀ c, E a c * signedRightAct R ν par (X c) bx a = R.leftMulMat act vX c * E a c)
    (hlY : ∀ c, E a c * signedRightAct R ν par (Y' c) by' a = R.leftMulMat act vY c * E a c)
    (hlW : ∀ c, E a c * signedRightAct R ν par (W c) (xor bx by') a = R.leftMulMat act vW c * E a c) :
    vW = (if by' && bx then -1 else 1 : ℂ) • R.leftMul μ vY a vX := by
  set s : ℂ := if by' && bx then -1 else 1
  refine sub_eq_zero.mp (hfaith a _ fun c => ?_)
  have hcomp : (R.leftMulMat act vW c - s • (R.leftMulMat act vY c * R.leftMulMat act vX c)) * E a c = 0 := by
    have e1 : R.leftMulMat act vW c * E a c =
        s • (E a c * signedRightAct R ν par (Y' c) by' a * signedRightAct R ν par (X c) bx a) := by
      rw [← hlW, hW, signedRightAct_mul R μ ν hν par hparMap hparJ (X c) (Y' c) bx by' (hpX c) a,
        Matrix.mul_smul]
      simp only [s, Matrix.mul_assoc]
    have e2 : E a c * signedRightAct R ν par (Y' c) by' a * signedRightAct R ν par (X c) bx a =
        R.leftMulMat act vY c * R.leftMulMat act vX c * E a c := by
      rw [hlY, Matrix.mul_assoc, hlX, ← Matrix.mul_assoc]
    rw [Matrix.sub_mul, e1, e2, Matrix.smul_mul, sub_self]
  have h := cancel_edge (hκ a c) (hEE a c) hcomp
  rw [R.leftMulMat_sub', R.leftMulMat_smul, ← R.leftMulMat_act_mul μ act hact]
  exact h

include hηP hηPν hκ hEE hPE hEP hfaith in
/-- **The edge carries the unit to the unit, with the signed right action**: the unit is even, and
if `E` preceded by its signed right action is the left action of `v` followed by `E`, then `v` is
the unit. -/
theorem edge_unit_signed (a : Lab) (v : R.Idx N a a → ℂ)
    (hl : ∀ c, E a c * signedRightAct R ν par (R.unitVec η c) false a = R.leftMulMat act v c * E a c) :
    v = R.unitVec η a := by
  refine R.edge_unit (η := η) (Pr := Pr) (act := act) (hηP := hηP) (ν := ν) (hηPν := hηPν) (E := E)
    (κ := κ) (hκ := hκ) (hEE := hEE) (hPE := hPE) (hEP := hEP) (hfaith := hfaith) a v fun c => ?_
  have h := hl c
  simp only [signedRightAct, gradPow, Bool.false_eq_true, ite_false, Matrix.mul_one] at h
  exact h

end Rows

end RegularFibre

end SymPlGH.Paper.OddMoment
