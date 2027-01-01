module

public import SymPlGH.Evaluation.Ordinary.FermionPairNeutralAlg

/-!
# Left multiplication by a central odd involution of the strand

See Lemma 17.19.

Let `μ` be an associative unital product on a word `A` in a regular fibre. An operator passing the product on the
right factor commutes with every left multiplication (`leftMulMat_comm_of_right`). An operator passing it on the left
factor is the left multiplication by its image of the unit (`mulVec_eq_leftMul_unit`), so it commutes with the left
multiplication by a central vector (`leftMulMat_comm_of_left`). The left multiplication by an odd vector of a graded
fibre whose generated maps are even and whose tensor structure multiplies the signs is odd
(`leftMulMat_grading_anti`), and by a vector squaring to the unit it is an involution (`leftMulMat_sq_unitVec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open SymPlGH.Algebra.Super (gradingOp sgn)
open scoped Kronecker

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)
  {A : Word L} (μ : F.homSpan (.tensor A A) A)

/-- **An operator passing the left multiplication by a vector commutes with its matrix.** -/
theorem leftMulMat_comm_of_pass {a : Lab} (u : R.Idx A a a → ℂ) (b : Lab) (H : Matrix (R.Idx A a b) (R.Idx A a b) ℂ)
    (hH : ∀ v, R.leftMul μ u b (H *ᵥ v) = H *ᵥ R.leftMul μ u b v) :
    H * R.leftMulMat μ u b = R.leftMulMat μ u b * H := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, leftMulMat_mulVec, leftMulMat_mulVec, hH]

/-- **An operator passing the product on the right factor commutes with every left multiplication.** -/
theorem leftMulMat_comm_of_right (H : ∀ a b, Matrix (R.Idx A a b) (R.Idx A a b) ℂ)
    (hH : ∀ {a m b : Lab} (y : R.Idx A a m → ℂ) (v : R.Idx A m b → ℂ),
      R.leftMul μ y b (H m b *ᵥ v) = H a b *ᵥ R.leftMul μ y b v) {a : Lab} (u : R.Idx A a a → ℂ) (b : Lab) :
    H a b * R.leftMulMat μ u b = R.leftMulMat μ u b * H a b :=
  R.leftMulMat_comm_of_pass μ u b (H a b) fun v => hH u v

variable (η : F.homSpan .empty A)
  (hη : μ.1 * (η.1 ⊗ₖ (1 : Mat F.dim A A)) = ofEquiv (Equiv.uniqueProd (Index F.dim A) Unit))

include hη in
/-- **An operator passing the product on the left factor is the left multiplication by its image of the unit.** -/
theorem mulVec_eq_leftMul_unit (H : ∀ a b, Matrix (R.Idx A a b) (R.Idx A a b) ℂ)
    (hH : ∀ {a m b : Lab} (y : R.Idx A a m → ℂ) (v : R.Idx A m b → ℂ),
      R.leftMul μ (H a m *ᵥ y) b v = H a b *ᵥ R.leftMul μ y b v) {a b : Lab} (v : R.Idx A a b → ℂ) :
    H a b *ᵥ v = R.leftMul μ (H a a *ᵥ R.unitVec η a) b v := by
  rw [hH]
  exact congrArg _ (R.leftMul_unit μ η hη a b v).symm

include hη in
/-- **A vector squaring to the unit multiplies as an involution.** -/
theorem leftMulMat_sq_unitVec
    (hμ : μ.1 * (μ.1 ⊗ₖ (1 : Mat F.dim A A)) =
      μ.1 * ((1 : Mat F.dim A A) ⊗ₖ μ.1) * ofEquiv (Equiv.prodAssoc (Index F.dim A) (Index F.dim A) (Index F.dim A)))
    {a : Lab} (u : R.Idx A a a → ℂ) (huu : R.leftMul μ u a u = R.unitVec η a) (b : Lab) :
    R.leftMulMat μ u b * R.leftMulMat μ u b = 1 := by
  have h := R.leftMulMat_sq μ η hμ hη u 1 (by rw [huu, one_smul]; rfl) b
  rwa [one_smul] at h

/-- **Left multiplication by an odd vector is odd** in a graded fibre whose generated maps are even and whose tensor
structure multiplies the signs. -/
theorem leftMulMat_grading_anti (par : ∀ W a b, R.Idx W a b → ZMod 2)
    (hparMap : ∀ {X Y : Word L} (f : F.homSpan X Y) (a b : Lab),
      R.map f a b * gradingOp (par X a b) = gradingOp (par Y a b) * R.map f a b)
    (hparJ : ∀ (X Y : Word L) (a c b : Lab) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ) (s t : ℂ),
      gradingOp (par X a b) *ᵥ x = s • x → gradingOp (par Y b c) *ᵥ y = t • y →
        gradingOp (par (.tensor X Y) a c) *ᵥ (R.J X Y a c *ᵥ relTensorVec b x y) =
          (s * t) • (R.J X Y a c *ᵥ relTensorVec b x y))
    {a : Lab} (u : R.Idx A a a → ℂ) (hu : gradingOp (par A a a) *ᵥ u = -u) (b : Lab) :
    gradingOp (par A a b) * R.leftMulMat μ u b = -(R.leftMulMat μ u b * gradingOp (par A a b)) := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  have hj : gradingOp (par A a b) *ᵥ (Pi.single j 1 : R.Idx A a b → ℂ) = sgn (par A a b j) • Pi.single j 1 := by
    funext i
    by_cases h : i = j
    · subst h; simp [gradingOp, mulVec_single]
    · simp [gradingOp, mulVec_single, h]
  have hu' : gradingOp (par A a a) *ᵥ u = (-1 : ℂ) • u := by rw [hu, neg_one_smul]
  rw [← mulVec_mulVec, leftMulMat_mulVec, Matrix.neg_mulVec, ← mulVec_mulVec, hj, mulVec_smul, leftMulMat_mulVec]
  simp only [leftMul]
  rw [mulVec_mulVec, ← hparMap, ← mulVec_mulVec, hparJ A A a b a u _ (-1) _ hu' hj, mulVec_smul, neg_one_mul,
    neg_smul]

end RegularFibre

end SymPlGH.Evaluation.Ordinary
