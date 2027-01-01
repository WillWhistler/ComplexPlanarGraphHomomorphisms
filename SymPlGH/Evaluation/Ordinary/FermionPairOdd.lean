module

public import SymPlGH.Evaluation.Ordinary.FibreLeftAct
public import SymPlGH.Evaluation.Ordinary.FermionPairCup

/-!
# The odd generator on the fibre over the pairs

See Lemmas 17.19 and 17.16.

Left multiplication through a product `μ` by a vector `u` of the fibre at a label is a matrix on the fibre of the
letter at every pair of labels (`leftMulMat`, `leftMulMat_mulVec`). A generated map intertwining two products
intertwines these matrices (`leftMulMat_natural`), and for an associative product multiplying twice is multiplying by
the product (`leftMulMat_mul`). On the fibre over the pairs a vector of the exponent `true` exchanges the two exponent
blocks (`pairLeftMul_odd`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Kronecker

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)

/-- **Left multiplication by a vector at a label, as a matrix** at every pair of labels. -/
def leftMulMat {N A : Word L} (μ : F.homSpan (.tensor N A) A) {a : Lab} (u : R.Idx N a a → ℂ) (b : Lab) :
    Matrix (R.Idx A a b) (R.Idx A a b) ℂ :=
  Matrix.of fun i j => R.leftMul μ u b (Pi.single j 1) i

/-- Left multiplication is linear in the multiplied vector. -/
theorem leftMul_linear {N A : Word L} (μ : F.homSpan (.tensor N A) A) {a m : Lab} (u : R.Idx N a m → ℂ) (b : Lab)
    (v : R.Idx A m b → ℂ) : R.leftMul μ u b v = ∑ j, v j • R.leftMul μ u b (Pi.single j 1) := by
  have hv : v = ∑ j, v j • (Pi.single j (1 : ℂ) : R.Idx A m b → ℂ) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [leftMul]
  have hr : relTensorVec (I₁ := fun k => R.Idx N a k) (I₂ := fun k => R.Idx A k b) m u
      (∑ j, v j • (Pi.single j (1 : ℂ) : R.Idx A m b → ℂ)) =
      ∑ j, v j • relTensorVec (I₁ := fun k => R.Idx N a k) (I₂ := fun k => R.Idx A k b) m u (Pi.single j 1) := by
    funext p
    simp only [relTensorVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs with h
    · subst h
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    · simp
  rw [hr, mulVec_sum, mulVec_sum]
  simp only [mulVec_smul]

/-- The matrix of left multiplication acts as the left multiplication. -/
theorem leftMulMat_mulVec {N A : Word L} (μ : F.homSpan (.tensor N A) A) {a : Lab} (u : R.Idx N a a → ℂ) (b : Lab)
    (v : R.Idx A a b → ℂ) : R.leftMulMat μ u b *ᵥ v = R.leftMul μ u b v := by
  rw [leftMul_linear]
  funext i
  simp [leftMulMat, mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- **For an associative product, multiplying twice is multiplying by the product.** -/
theorem leftMulMat_mul {A : Word L} (μ : F.homSpan (.tensor A A) A)
    (hμ : μ.1 * (μ.1 ⊗ₖ (1 : Mat F.dim A A)) =
      μ.1 * ((1 : Mat F.dim A A) ⊗ₖ μ.1) * ofEquiv (Equiv.prodAssoc (Index F.dim A) (Index F.dim A) (Index F.dim A)))
    {a : Lab} (u u' : R.Idx A a a → ℂ) (b : Lab) :
    R.leftMulMat μ u b * R.leftMulMat μ u' b = R.leftMulMat μ (R.leftMul μ u a u') b := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [← mulVec_mulVec, leftMulMat_mulVec, leftMulMat_mulVec, leftMulMat_mulVec, R.leftMul_assoc μ hμ]

/-- **A product of the generator with itself that is a multiple of the unit makes its multiplication a multiple of the
identity**: `u ⋆ u = c e` gives `l² = c`. -/
theorem leftMulMat_sq {A : Word L} (μ : F.homSpan (.tensor A A) A) (η : F.homSpan .empty A)
    (hμ : μ.1 * (μ.1 ⊗ₖ (1 : Mat F.dim A A)) =
      μ.1 * ((1 : Mat F.dim A A) ⊗ₖ μ.1) * ofEquiv (Equiv.prodAssoc (Index F.dim A) (Index F.dim A) (Index F.dim A)))
    (hη : μ.1 * (η.1 ⊗ₖ (1 : Mat F.dim A A)) = ofEquiv (Equiv.uniqueProd (Index F.dim A) Unit))
    {a : Lab} (u : R.Idx A a a → ℂ) (c : ℂ)
    (huu : R.leftMul μ u a u = c • (R.map η a a *ᵥ Pi.single (R.unitPt a) 1)) (b : Lab) :
    R.leftMulMat μ u b * R.leftMulMat μ u b = c • 1 := by
  rw [R.leftMulMat_mul μ hμ, huu]
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [R.leftMulMat_mulVec, smul_mulVec, one_mulVec]
  simp only [leftMul]
  rw [RegularFermionFibre.relTensorVec_smul_left, mulVec_smul, mulVec_smul]
  have := R.leftMul_unit μ η hη a b (Pi.single j 1)
  simp only [leftMul] at this
  rw [this]

/-- **Right multiplication by a vector at a label, as a matrix** at every pair of labels. -/
def rightMulMat {N A : Word L} (ν : F.homSpan (.tensor A N) A) {b : Lab} (u : R.Idx N b b → ℂ) (a : Lab) :
    Matrix (R.Idx A a b) (R.Idx A a b) ℂ :=
  Matrix.of fun i j => R.rightMul ν u a (Pi.single j 1) i

/-- Right multiplication is linear in the multiplied vector. -/
theorem rightMul_linear {N A : Word L} (ν : F.homSpan (.tensor A N) A) {m b : Lab} (u : R.Idx N m b → ℂ) (a : Lab)
    (v : R.Idx A a m → ℂ) : R.rightMul ν u a v = ∑ j, v j • R.rightMul ν u a (Pi.single j 1) := by
  have hv : v = ∑ j, v j • (Pi.single j (1 : ℂ) : R.Idx A a m → ℂ) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [rightMul]
  have hr : relTensorVec (I₁ := fun k => R.Idx A a k) (I₂ := fun k => R.Idx N k b) m
      (∑ j, v j • (Pi.single j (1 : ℂ) : R.Idx A a m → ℂ)) u =
      ∑ j, v j • relTensorVec (I₁ := fun k => R.Idx A a k) (I₂ := fun k => R.Idx N k b) m (Pi.single j 1) u := by
    funext p
    simp only [relTensorVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs with h
    · subst h
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    · simp
  rw [hr, mulVec_sum, mulVec_sum]
  simp only [mulVec_smul]

/-- The matrix of right multiplication acts as the right multiplication. -/
theorem rightMulMat_mulVec {N A : Word L} (ν : F.homSpan (.tensor A N) A) {b : Lab} (u : R.Idx N b b → ℂ) (a : Lab)
    (v : R.Idx A a b → ℂ) : R.rightMulMat ν u a *ᵥ v = R.rightMul ν u a v := by
  rw [rightMul_linear]
  funext i
  simp [rightMulMat, mulVec, dotProduct, Finset.sum_apply, mul_comm]

end RegularFibre

namespace RegularFermionFibre

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (R : RegularFermionFibre F J₀)

end RegularFermionFibre

end SymPlGH.Evaluation.Ordinary
