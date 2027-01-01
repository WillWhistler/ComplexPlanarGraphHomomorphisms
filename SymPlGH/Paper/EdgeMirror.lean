module

public import SymPlGH.Paper.OddMomentEdge

/-!
# The edge with the two sides exchanged (Lemma 17.20, second half)

The mirror half of the edge lemma of the section on a nonzero moment at an odd degree. Let `Φ` be a
linear map of the strand at every label that preserves the parities (as every map does in the
coordinates of the hidden structure), such that the edge `E`, preceded by the left action of a
homogeneous element `x` of degree `|x|`, is the right action of `Φ(x)` followed by `E`, the right
action of `Φ(x)` being the right multiplication by `Φ(x)` after the parity operator to the power `|x|`
(`signedRightAct`). At a column label at which the right action is faithful:

* `edge_mirror_reverses_products_signed`: `Φ(x y) = (-1)^(|x||y|) Φ(y) Φ(x)`;
* `edge_mirror_unit_signed`: `Φ` carries the unit to the unit.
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

section Columns

variable (hfaith' : ∀ c (w : R.Idx N c c → ℂ), (∀ a, R.rightMulMat ν w a * R.map Pr a c = 0) → w = 0)

include hact hν hparMap hparJ hκ hEE hfaith' in
/-- **The edge with the two sides exchanged reverses products** (the second half of the edge lemma):
let `Φ` be a linear map of the strand at the column label `c` that commutes with the parity, and let
the edge `E`, preceded by the left action of `X`, of `Y` and of the product `W = X Y`, be the right
action of `Φ(X)`, `Φ(Y)`, `Φ(W)` followed by `E`, the right action of `Φ(X)` taken with the parity
operator to the power `|X|`, and so on. If `Y` is homogeneous of degree `|Y|` and the right action is
faithful at `c`, then `Φ(X Y) = (-1)^(|X||Y|) Φ(Y) Φ(X)`. -/
theorem edge_mirror_reverses_products_signed (c : Lab) (Φ : Matrix (R.Idx N c c) (R.Idx N c c) ℂ)
    (hΦγ : ∀ v, Φ *ᵥ (gradingOp (par N c c) *ᵥ v) = gradingOp (par N c c) *ᵥ (Φ *ᵥ v))
    (X Y' W : ∀ a, R.Idx N a a → ℂ) (bx by' : Bool)
    (hW : ∀ a, W a = R.leftMul μ (X a) a (Y' a))
    (hpY : gradingOp (par N c c) *ᵥ Y' c = if by' then -Y' c else Y' c)
    (hlX : ∀ a, E a c * R.leftMulMat act (X a) c = signedRightAct R ν par (Φ *ᵥ X c) bx a * E a c)
    (hlY : ∀ a, E a c * R.leftMulMat act (Y' a) c = signedRightAct R ν par (Φ *ᵥ Y' c) by' a * E a c)
    (hlW : ∀ a, E a c * R.leftMulMat act (W a) c =
      signedRightAct R ν par (Φ *ᵥ W c) (xor bx by') a * E a c) :
    Φ *ᵥ W c = (if bx && by' then -1 else 1 : ℂ) • R.leftMul μ (Φ *ᵥ Y' c) c (Φ *ᵥ X c) := by
  refine R.edge_anti' μ Pr act hact ν hν par hparMap hparJ E κ hκ hEE hfaith' c X Y' W bx by'
    (Φ *ᵥ X c) (Φ *ᵥ Y' c) (Φ *ᵥ W c) hW hlX hlY hlW ?_
  rw [← hΦγ, hpY]
  cases by' <;> simp [mulVec_neg]

include hηP hηPν hκ hEE hPE hEP hfaith' in
/-- **The edge with the two sides exchanged carries the unit to the unit**: if `E`, preceded by the
left action of the unit, is the right action of `Φ(1)` followed by `E` (the unit being even), then
`Φ(1)` is the unit. -/
theorem edge_mirror_unit_signed (c : Lab) (Φ : Matrix (R.Idx N c c) (R.Idx N c c) ℂ)
    (hl : ∀ a, E a c * R.leftMulMat act (R.unitVec η a) c =
      signedRightAct R ν par (Φ *ᵥ R.unitVec η c) false a * E a c) :
    Φ *ᵥ R.unitVec η c = R.unitVec η c := by
  refine R.edge_unit' (η := η) (Pr := Pr) (act := act) (hηP := hηP) (ν := ν) (hηPν := hηPν) (E := E)
    (κ := κ) (hκ := hκ) (hEE := hEE) (hPE := hPE) (hEP := hEP) (hfaith' := hfaith') c _ fun a => ?_
  have h := hl a
  simp only [signedRightAct, gradPow, Bool.false_eq_true, ite_false, Matrix.mul_one] at h
  exact h

end Columns

end RegularFibre

end SymPlGH.Paper.OddMoment
