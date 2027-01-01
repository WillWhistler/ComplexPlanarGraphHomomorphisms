module

public import SymPlGH.Evaluation.Ordinary.FermionPairNeutralAlg

/-!
# The edge on the odd generator

Lemmas 17.20 and 17.27 (at an odd input the extra minus sign cancels `i^2`).

An edge `E` of an odd letter carries right multiplication by an element `y` of the neutral fibre at its input label to
left multiplication by its image `Ψ y` under an even super anti-isomorphism at its output label, after the grading
for odd `y`, and left multiplication to right multiplication through a second one. Let `u` be the odd central
generator, squaring to the unit. Put `w = Ψ u` and `φ = w ⋆ u`. Then `w = φ ⋆ u`, and `φ ⋆ φ = -e` since
`w ⋆ w = -e` and `u` is central. If `E` carries right multiplication by an even `y` to left multiplication by `φ`,
then left multiplication by `u` at the output passes the edge as the right multiplication by `-y`, then by `u` and the
grading of the input (`edge_left_of_right`, `RegularFibre.edge_left_odd`); likewise on the other side
(`RegularFibre.edge_right_odd`). The actions need only be unital up to a projection, since the unit acts as the
identity on the multiplications by `u`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)
  {N Y : Word L} (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N)
  (hμ : μ.1 * (μ.1 ⊗ₖ (1 : Mat F.dim N N)) =
    μ.1 * ((1 : Mat F.dim N N) ⊗ₖ μ.1) * ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim N)))
  (hηL : μ.1 * (η.1 ⊗ₖ (1 : Mat F.dim N N)) = ofEquiv (Equiv.uniqueProd (Index F.dim N) Unit))
  (hηR : μ.1 * ((1 : Mat F.dim N N) ⊗ₖ η.1) = ofEquiv (Equiv.prodUnique (Index F.dim N) Unit))

section Left

variable (act : F.homSpan (.tensor N Y) Y)
  (hact : act.1 * (μ.1 ⊗ₖ (1 : Mat F.dim Y Y)) =
    act.1 * ((1 : Mat F.dim N N) ⊗ₖ act.1) * ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim Y)))

include hact in
/-- **The left multiplications of a module compose as the product.** -/
theorem leftMulMat_act_mul {a : Lab} (x y : R.Idx N a a → ℂ) (b : Lab) :
    R.leftMulMat act x b * R.leftMulMat act y b = R.leftMulMat act (R.leftMul μ x a y) b := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [← mulVec_mulVec, leftMulMat_mulVec, leftMulMat_mulVec, leftMulMat_mulVec, R.leftMul_act_assoc μ act hact]

end Left

section Right

variable (ν : F.homSpan (.tensor Y N) Y)
  (hν : ν.1 * ((1 : Mat F.dim Y Y) ⊗ₖ μ.1) =
    ν.1 * (ν.1 ⊗ₖ (1 : Mat F.dim N N)) * (ofEquiv (Equiv.prodAssoc (Index F.dim Y) (Index F.dim N) (Index F.dim N)))ᴴ)

include hν in
/-- **A right module action multiplies as the product**: `(v y) x = v (y x)`. -/
theorem rightMul_act_assoc {a m m' : Lab} (v : R.Idx Y a m → ℂ) (y : R.Idx N m m' → ℂ) (b : Lab)
    (x : R.Idx N m' b → ℂ) : R.rightMul ν x a (R.rightMul ν y a v) = R.rightMul ν (R.leftMul μ y b x) a v := by
  simp only [rightMul, leftMul]
  have h1 := R.j_natural ν ⟨1, F.one_mem N⟩ a b m'
    (R.J Y N a m' *ᵥ relTensorVec (I₁ := fun k => R.Idx Y a k) (I₂ := fun k => R.Idx N k m') m v y) x
  have h2 := R.j_natural ⟨1, F.one_mem Y⟩ μ a b m v
    (R.J N N m b *ᵥ relTensorVec (I₁ := fun k => R.Idx N m k) (I₂ := fun k => R.Idx N k b) m' y x)
  rw [R.map_one, one_mulVec] at h1 h2
  have key : R.map ν a b * R.map (⟨(1 : Mat F.dim Y Y) ⊗ₖ μ.1, F.tensor_mem (F.one_mem Y) μ.2⟩ :
        F.homSpan (.tensor Y (.tensor N N)) (.tensor Y N)) a b =
      R.map ν a b * R.map (⟨ν.1 ⊗ₖ (1 : Mat F.dim N N), F.tensor_mem ν.2 (F.one_mem N)⟩ :
        F.homSpan (.tensor (.tensor Y N) N) (.tensor Y N)) a b * R.map (assocInv Y N N) a b := by
    rw [← R.map_comp, ← R.map_comp, ← R.map_comp]
    congr 1
    exact Subtype.ext (by simp only [Matrix.mul_assoc] at hν ⊢; exact hν)
  rw [← h1, ← h2, ← R.assocInv_mulVec Y N N a m m' b v y x]
  simp only [mulVec_mulVec]
  simp only [← Matrix.mul_assoc]
  rw [key]

include hν in
/-- **The right multiplications of a module compose as the product, in reverse.** -/
theorem rightMulMat_act_mul {b : Lab} (x y : R.Idx N b b → ℂ) (a : Lab) :
    R.rightMulMat ν x a * R.rightMulMat ν y a = R.rightMulMat ν (R.leftMul μ y b x) a := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [← mulVec_mulVec, rightMulMat_mulVec, rightMulMat_mulVec, rightMulMat_mulVec, R.rightMul_act_assoc μ ν hν]

end Right

end RegularFibre

end SymPlGH.Evaluation.Ordinary
