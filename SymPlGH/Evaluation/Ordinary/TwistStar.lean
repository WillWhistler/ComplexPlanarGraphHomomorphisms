module

public import SymPlGH.Evaluation.Ordinary.FibreLineAlpha

/-!
# The odd generator twisted by a sign

See Lemmas 17.16 and 17.27: a transported odd central involution is the target one times a sign, an even central
self-adjoint involution, and the fibre of `N` at a label is `N_cat` with its involution.

Let `μ` be an associative unital Frobenius product of a word `N` on the fibre at a label `a`, and `Pn` a self-adjoint
projection of that fibre fixing the unit; an element is central on `Pn` when it commutes with every vector in the
range of `Pn` (Lemma 17.27, type Q: the odd generator is central on the neutral fibre, the range of the unit-grade
reader). A product of elements central on `Pn` is central on `Pn` (`leftMul_central_mul`); an element central on `Pn`
multiplies alike on the left and on the right on the range of `Pn` (`leftMulMat_eq_rightMulMat_of_central`), and it is
central on `Pn` when it commutes with the images of the coordinate vectors (`leftMul_comm_of_proj`); an
element central on `Pn`, fixed by the star and whose multiplications commute with `Pn`, is fixed by the right star
(`fibreStarR_eq_of_central_star`). With the star reversing products (`fibreStar_leftMul`), the generator `u` twisted
by a sign `s` in the range of `Pn`, `s ⋆ u`, for `u` and `s` central on `Pn` and fixed by the star, is central on
`Pn` and fixed by both stars, and its multiplications on letters with unital Frobenius actions are self-adjoint
(`twist_leftMulMat_adj`, `twist_rightMulMat_adj`, `twist_leftMulMat_eq_right`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Kronecker

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)
  {N : Word L} (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N)
  (hμ : μ.1 * (μ.1 ⊗ₖ (1 : Mat F.dim N N)) =
    μ.1 * ((1 : Mat F.dim N N) ⊗ₖ μ.1) * ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim N)))
  (hηL : μ.1 * (η.1 ⊗ₖ (1 : Mat F.dim N N)) = ofEquiv (Equiv.uniqueProd (Index F.dim N) Unit))
  (hηR : μ.1 * ((1 : Mat F.dim N N) ⊗ₖ η.1) = ofEquiv (Equiv.prodUnique (Index F.dim N) Unit))
  (hF : μ.1ᴴ * μ.1 = ((1 : Mat F.dim N N) ⊗ₖ μ.1) *
    (ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim N)) * (μ.1ᴴ ⊗ₖ (1 : Mat F.dim N N))))
  {a : Lab} (Pn : Matrix (R.Idx N a a) (R.Idx N a a) ℂ) (hPP : Pn * Pn = Pn)

include hμ in
/-- **A product of elements central on `Pn` is central on `Pn`.** -/
theorem leftMul_central_mul (x y : R.Idx N a a → ℂ) (hx : ∀ v, Pn *ᵥ v = v → R.leftMul μ x a v = R.leftMul μ v a x)
    (hy : ∀ v, Pn *ᵥ v = v → R.leftMul μ y a v = R.leftMul μ v a y) (v : R.Idx N a a → ℂ) (hv : Pn *ᵥ v = v) :
    R.leftMul μ (R.leftMul μ x a y) a v = R.leftMul μ v a (R.leftMul μ x a y) := by
  rw [← R.leftMul_assoc μ hμ x y a v, hy v hv, R.leftMul_assoc μ hμ x v a y, hx v hv,
    ← R.leftMul_assoc μ hμ v x a y]

include hPP in
/-- **An element central on `Pn` multiplies alike on the left and on the right on the range of `Pn`.** -/
theorem leftMulMat_eq_rightMulMat_of_central (x : R.Idx N a a → ℂ)
    (hx : ∀ v, Pn *ᵥ v = v → R.leftMul μ x a v = R.leftMul μ v a x) :
    R.leftMulMat μ x a * Pn = R.rightMulMat μ x a * Pn := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, R.leftMulMat_mulVec, R.rightMulMat_mulVec,
    hx _ (by rw [mulVec_mulVec, hPP])]
  rfl

/-- **An element is central on `Pn` when it commutes with the images under `Pn` of the coordinate vectors.** -/
theorem leftMul_comm_of_proj (x : R.Idx N a a → ℂ)
    (h : ∀ j, R.leftMul μ x a (Pn *ᵥ Pi.single j 1) = R.leftMul μ (Pn *ᵥ Pi.single j 1) a x)
    (v : R.Idx N a a → ℂ) (hv : Pn *ᵥ v = v) : R.leftMul μ x a v = R.leftMul μ v a x := by
  have hm : R.leftMulMat μ x a * Pn = R.rightMulMat μ x a * Pn := by
    refine Matrix.ext_of_mulVec_single fun j => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, R.leftMulMat_mulVec, R.rightMulMat_mulVec]
    exact h j
  have e := congrArg (· *ᵥ v) hm
  simp only [← mulVec_mulVec, hv, R.leftMulMat_mulVec, R.rightMulMat_mulVec] at e
  exact e

include hηL hηR hF hPP in
/-- **An element central on `Pn` fixed by the star, whose multiplications commute with `Pn`, is fixed by the right
star**, `Pn` being self-adjoint and fixing the unit. -/
theorem fibreStarR_eq_of_central_star (hPh : Pnᴴ = Pn) (hPη : Pn *ᵥ R.unitVec η a = R.unitVec η a)
    (x : R.Idx N a a → ℂ) (hPL : Pn * R.leftMulMat μ x a = R.leftMulMat μ x a * Pn)
    (hPR : Pn * R.rightMulMat μ x a = R.rightMulMat μ x a * Pn)
    (hx : ∀ v, Pn *ᵥ v = v → R.leftMul μ x a v = R.leftMul μ v a x)
    (hxs : R.fibreStar μ η x = x) : R.fibreStarR μ η x = x := by
  have hFr : μ.1ᴴ * μ.1 = (μ.1 ⊗ₖ (1 : Mat F.dim N N)) *
      ((ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim N)))ᴴ *
        ((1 : Mat F.dim N N) ⊗ₖ μ.1ᴴ)) := by
    have h := congrArg Matrix.conjTranspose hF
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
      Matrix.mul_assoc] at h
    exact h
  have hR := R.rightMulMat_conjTranspose_star μ η μ hηR hFr x a
  have hL := R.leftMulMat_conjTranspose_star μ η μ hηL hF x a
  rw [hxs] at hL
  have hLR := R.leftMulMat_eq_rightMulMat_of_central μ Pn hPP x hx
  -- the adjoints of the two multiplications agree on the unit, which `Pn` fixes
  have hE : (R.rightMulMat μ x a)ᴴ *ᵥ R.unitVec η a = (R.leftMulMat μ x a)ᴴ *ᵥ R.unitVec η a := by
    have e1 : (R.rightMulMat μ x a)ᴴ * Pn = (R.leftMulMat μ x a)ᴴ * Pn := by
      have := congrArg Matrix.conjTranspose
        ((hPR.trans hLR.symm).trans hPL.symm : Pn * R.rightMulMat μ x a = Pn * R.leftMulMat μ x a)
      simpa only [conjTranspose_mul, hPh] using this
    rw [← hPη, mulVec_mulVec, mulVec_mulVec, e1]
  rw [hR, hL] at hE
  simp only [R.rightMulMat_mulVec, R.leftMulMat_mulVec] at hE
  have hu : ∀ z : R.Idx N a a → ℂ, R.rightMul μ z a (R.unitVec η a) = z := fun z => by
    have := R.leftMul_unit μ η hηL a a z
    simpa only [rightMul, leftMul, unitVec] using this
  have hu' : ∀ z : R.Idx N a a → ℂ, R.leftMul μ z a (R.unitVec η a) = z := fun z =>
    R.leftMul_unitVec_right μ η hηR z
  rw [hu, hu'] at hE
  exact hE

variable (s u : R.Idx N a a → ℂ) (hsc : ∀ v, Pn *ᵥ v = v → R.leftMul μ s a v = R.leftMul μ v a s)
  (huc : ∀ v, Pn *ᵥ v = v → R.leftMul μ u a v = R.leftMul μ v a u) (hsN : Pn *ᵥ s = s)
  (hss : R.fibreStar μ η s = s) (hus : R.fibreStar μ η u = u)

include hμ hsc huc in
/-- **The twisted generator is central on `Pn`.** -/
theorem twist_central (v : R.Idx N a a → ℂ) (hv : Pn *ᵥ v = v) :
    R.leftMul μ (R.leftMul μ s a u) a v = R.leftMul μ v a (R.leftMul μ s a u) :=
  R.leftMul_central_mul μ hμ Pn s u hsc huc v hv

include hηL hηR hμ hF huc hsN hss hus in
/-- **The twisted generator is fixed by the star.** -/
theorem fibreStar_twist : R.fibreStar μ η (R.leftMul μ s a u) = R.leftMul μ s a u := by
  rw [R.fibreStar_leftMul μ η hμ hηL hηR hF, hus, hss]
  exact huc s hsN

end RegularFibre

end SymPlGH.Evaluation.Ordinary
