module

public import SymPlGH.Evaluation.Ordinary.FermionPairNeutralAlg

/-!
# The odd generator of a neutral fibre of type Q in a graded regular fibre

Lemma 17.27 (for type Q, left and right multiplication by the two odd generators are commuting odd involutions
`l`, `r`, and the odd ordinary centre is a line), Lemma 17.16 (the neutral fibre as a superalgebra with
involution), Lemma 17.19.

Let `μ` be an associative unital Frobenius product on `N` in a graded regular fibre whose generated maps are even. The
multiplications by the fibre of `N` at a label are closed under the adjoint and graded, so when no graded block is of
matrix type the neutral fibre has a chart of type Q (`oddChart`) and an odd generator `u = oddU` at every label. The
chart is onto (`oddChart_surj`) and carries the involution to the star of the fibre (`fibreStar_oddChart`), so `u`
is its own star on both sides (`fibreStar_oddU`, `fibreStarR_oddU`). Hence `u` is odd, squares to the unit, is
central (`oddU_central`, `leftMulMat_oddU_eq_right`), and its left and right multiplications on any letter with a
unital Frobenius action are self-adjoint (`leftMulMat_oddU_adj`, `rightMulMat_oddU_adj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open SymPlGH.Algebra.SuperStar
open SymPlGH.Algebra.Super (gradingOp)
open scoped Kronecker

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)
  (par : ∀ W a b, R.Idx W a b → ZMod 2)
  (hparMap : ∀ {X Y : Word L} (f : F.homSpan X Y) (a b : Lab),
    R.map f a b * gradingOp (par X a b) = gradingOp (par Y a b) * R.map f a b)
  (hparJ : ∀ (X Y : Word L) (a c b : Lab) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ) (s t : ℂ),
    gradingOp (par X a b) *ᵥ x = s • x → gradingOp (par Y b c) *ᵥ y = t • y →
      gradingOp (par (.tensor X Y) a c) *ᵥ (R.J X Y a c *ᵥ relTensorVec b x y) =
        (s * t) • (R.J X Y a c *ᵥ relTensorVec b x y))
  {N : Word L} (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N)
  (hμ : μ.1 * (μ.1 ⊗ₖ (1 : Mat F.dim N N)) =
    μ.1 * ((1 : Mat F.dim N N) ⊗ₖ μ.1) * ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim N)))
  (hηL : μ.1 * (η.1 ⊗ₖ (1 : Mat F.dim N N)) = ofEquiv (Equiv.uniqueProd (Index F.dim N) Unit))
  (hηR : μ.1 * ((1 : Mat F.dim N N) ⊗ₖ η.1) = ofEquiv (Equiv.prodUnique (Index F.dim N) Unit))
  (hF : μ.1ᴴ * μ.1 = ((1 : Mat F.dim N N) ⊗ₖ μ.1) *
    (ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim N)) * (μ.1ᴴ ⊗ₖ (1 : Mat F.dim N N))))

include hηL hF in
/-- The multiplications by the fibre of `N` at a label are closed under the adjoint. -/
theorem frobenius_hstar (a : Lab) (x : R.Idx N a a → ℂ) :
    ∃ x', (R.leftMulMat μ x a)ᴴ = R.leftMulMat μ x' a :=
  ⟨_, R.leftMulMat_conjTranspose_star μ η μ hηL hF x a⟩

include hparMap hparJ in
/-- The multiplications by the fibre of `N` at a label are graded. -/
theorem frobenius_hgr (a : Lab) (x : R.Idx N a a → ℂ) :
    gradingOp (par N a a) * R.leftMulMat μ x a * gradingOp (par N a a) =
      R.leftMulMat μ (gradingOp (par N a a) *ᵥ x) a :=
  R.leftMulMat_grading par hparMap hparJ μ x a

variable (hq : ∀ a l, ¬ (R.gradedNeutralAlg par μ η hμ hηL (R.frobenius_hstar μ η hηL hF)
      (R.frobenius_hgr par hparMap hparJ μ)  a).MinimalCentral
    ((R.gradedBlocks par μ η hμ hηL (R.frobenius_hstar μ η hηL hF) (R.frobenius_hgr par hparMap hparJ μ) a).z l))

/-- **The chart of type Q of the neutral fibre** of a Frobenius product with no graded block of matrix type. -/
def oddChart : QueerNeutralChart R par N μ η :=
  R.queerChart par hparMap hparJ μ η hμ hηL hηR (R.frobenius_hstar μ η hηL hF) (R.frobenius_hgr par hparMap hparJ μ)
    hq

/-- **The odd generator of the neutral fibre** at a label. -/
abbrev oddU (a : Lab) : R.Idx N a a → ℂ := (R.oddChart par hparMap hparJ μ η hμ hηL hηR hF hq).oddGen a

include hF in
/-- The right Frobenius law of the product, the adjoint of its left Frobenius law. -/
theorem frobenius_right :
    μ.1ᴴ * μ.1 = (μ.1 ⊗ₖ (1 : Mat F.dim N N)) *
      ((ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim N)))ᴴ *
        ((1 : Mat F.dim N N) ⊗ₖ μ.1ᴴ)) := by
  have h := congrArg Matrix.conjTranspose hF
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
    Matrix.mul_assoc] at h
  exact h

end RegularFibre

end SymPlGH.Evaluation.Ordinary
