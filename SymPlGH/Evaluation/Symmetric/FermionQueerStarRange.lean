module

public import SymPlGH.Evaluation.Symmetric.FermionQueerStar
public import SymPlGH.Evaluation.Symmetric.FermionQueerRange

/-!
# The star of the coordinate superalgebra on the range of a projection of the neutral fibre

See Lemmas 17.16 and 17.27 (type Q: the odd central involution is self-adjoint) and
Section 17 (the vacuum range `N`).

The star of the fibre is `x ↦ L_x^* η` for a Frobenius product with unit `η`. When a self-adjoint matrix `T` fixes the
unit vector and commutes with the left multiplication by `x`, it fixes the star of `x` (`mulVec_fibreStar_of_comm`).
So when the range of a projection resolved by orthonormal points is invariant under the star of a component, the star
of the component of a coordinate vector is the component of its star (`fibreStar_superComp_range`): both lie in the
range, and they have the same inner products with every component there.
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

/-- **A self-adjoint matrix fixing the unit and commuting with the left multiplication by a vector fixes its star.**
-/
theorem mulVec_fibreStar_of_comm
    (hηL : μ.1 * (η.1 ⊗ₖ (1 : Mat F.dim N N)) = ofEquiv (Equiv.uniqueProd (Index F.dim N) Unit))
    (hηR : μ.1 * ((1 : Mat F.dim N N) ⊗ₖ η.1) = ofEquiv (Equiv.prodUnique (Index F.dim N) Unit))
    (hF : μ.1ᴴ * μ.1 = ((1 : Mat F.dim N N) ⊗ₖ μ.1) *
      (ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim N)) * (μ.1ᴴ ⊗ₖ (1 : Mat F.dim N N))))
    {a : Lab} (v : R.Idx N a a → ℂ) (T : Matrix (R.Idx N a a) (R.Idx N a a) ℂ) (hT : Tᴴ = T)
    (hTη : T *ᵥ R.unitVec η a = R.unitVec η a) (hTL : T * R.leftMulMat μ v a = R.leftMulMat μ v a * T) :
    T *ᵥ R.fibreStar μ η v = R.fibreStar μ η v := by
  have hs : R.fibreStar μ η v = (R.leftMulMat μ v a)ᴴ *ᵥ R.unitVec η a := by
    rw [R.leftMulMat_conjTranspose_star μ η μ hηL hF v a, R.leftMulMat_mulVec_unit μ η hηR]
  have hc : T * (R.leftMulMat μ v a)ᴴ = (R.leftMulMat μ v a)ᴴ * T := by
    have h := congrArg Matrix.conjTranspose hTL
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hT] at h
    exact h.symm
  rw [hs, Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec, hTη]

end RegularFibre

end SymPlGH.Evaluation.Ordinary

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open scoped Kronecker ComplexOrder
open SymPlGH.Evaluation.Ordinary (flipLabel relTensorVec RegularFermionFibre RegularFibre)
open SymPlGH.Algebra.SuperStar

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}

namespace GeneratedReading

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {P : PointedLabels d (J₀ × Bool)} {f : Q} {ε : f ⊗ f ≅ 𝟙_ Q}
  (Mv : FermionMove P f ε) {L : Type} {F : Alphabet L} (R : GeneratedReading d F) (Lf : LeftFermion Mv)
  {N : Word L} {m m' : ℕ} {U : Fin m → (𝟙_ Q ⟶ R.w N)} {V : Fin m' → (f ⟶ R.w N)}
  (hu : ∀ i i', U i' ≫ d.adjoint (U i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
  (hw : ∀ j j', V j' ≫ d.adjoint (V j) = (if j = j' then (1 : ℂ) else 0) • 𝟙 _)
  {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) (s : ℂ)
  (μ : F.homSpan (.tensor N N) N) {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ}
  (hee : ∀ i j, (λ_ (𝟙_ Q)).inv ≫ (U i ⊗ₘ U j) ≫ R.pointMul μ = ∑ k, M (.inl i) (.inl j) (.inl k) • U k)
  (heo : ∀ i j, (λ_ f).inv ≫ (U i ⊗ₘ V j) ≫ R.pointMul μ = ∑ k, M (.inl i) (.inr j) (.inr k) • V k)
  (hoe : ∀ i j, (ρ_ f).inv ≫ (V i ⊗ₘ U j) ≫ R.pointMul μ = ∑ k, M (.inr i) (.inl j) (.inr k) • V k)
  (hoo : ∀ i j, ε.inv ≫ (V i ⊗ₘ V j) ≫ R.pointMul μ = ∑ k, M (.inr i) (.inr j) (.inl k) • U k)
  (hshape : ∀ a b k, M a b k ≠ 0 → ptPar a + ptPar b = ptPar k)
  (hmulA : ∀ x y k, A.mul x y (eqv k) = ∑ a, ∑ b, s * M a b k * x (eqv a) * y (eqv b))

include hu hw hee heo hoe hoo hshape hmulA in
/-- **The star of the fibre is the star of the coordinate algebra on the range of a projection** resolved by
orthonormal points (Lemma 17.16 on `N`), when the range contains the star of the component. -/
theorem fibreStar_superComp_range (hs : s ≠ 0) (η : F.homSpan .empty N)
    (hηL : μ.1 * (η.1 ⊗ₖ (1 : Mat F.dim N N)) = ofEquiv (Equiv.uniqueProd (Index F.dim N) Unit))
    (hηR : μ.1 * ((1 : Mat F.dim N N) ⊗ₖ η.1) = ofEquiv (Equiv.prodUnique (Index F.dim N) Unit))
    (hF : μ.1ᴴ * μ.1 = ((1 : Mat F.dim N N) ⊗ₖ μ.1) *
      (ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim N)) * (μ.1ᴴ ⊗ₖ (1 : Mat F.dim N N))))
    {e : Fin m ⊕ Fin m' → ℂ} (hη : R.e₀.inv ≫ R.G η = ∑ k, e (.inl k) • U k) (he : ∀ j, e (.inr j) = 0)
    (hue : ∀ k, A.u (eqv k) = s⁻¹ * e k) (p : R.w N ⟶ R.w N)
    (htot : ∀ (b : J₀) (t : Bool) (h : P.obj (b, false) ⟶ R.w N ⊗ P.obj (b, t)), h ≫ (p ▷ P.obj (b, t)) = h →
      h ≫ ((∑ i, d.adjoint (U i) ≫ U i + ∑ j, d.adjoint (V j) ≫ V j) ▷ P.obj (b, t)) = h)
    (hU : ∀ i, U i ≫ p = U i) (hV : ∀ j, V j ≫ p = V j) (x : Fin A.N → ℂ) (b : J₀)
    (hstar : (R.fermionFibre Mv).liftPair (fun a c => R.fibreMor P p a c) b b *ᵥ
        (R.fermionFibre Mv).pairFibre.fibreStar μ η (R.superComp Mv Lf U V eqv s x b) =
      (R.fermionFibre Mv).pairFibre.fibreStar μ η (R.superComp Mv Lf U V eqv s x b)) :
    (R.fermionFibre Mv).pairFibre.fibreStar μ η (R.superComp Mv Lf U V eqv s x b) =
      R.superComp Mv Lf U V eqv s (A.sstar x) b := by
  set w₁ := (R.fermionFibre Mv).pairFibre.fibreStar μ η (R.superComp Mv Lf U V eqv s x b) with hw₁
  set w₂ := R.superComp Mv Lf U V eqv s (A.sstar x) b with hw₂
  have hdot : ∀ z : Fin A.N → ℂ, star w₁ ⬝ᵥ R.superComp Mv Lf U V eqv s z b =
      star w₂ ⬝ᵥ R.superComp Mv Lf U V eqv s z b := fun z => by
    have hs₁ : w₁ = ((R.fermionFibre Mv).pairFibre.leftMulMat μ (R.superComp Mv Lf U V eqv s x b) b)ᴴ *ᵥ
        (R.fermionFibre Mv).pairFibre.unitVec η b := by
      rw [hw₁, (R.fermionFibre Mv).pairFibre.leftMulMat_conjTranspose_star μ η μ hηL hF _ b,
        (R.fermionFibre Mv).pairFibre.leftMulMat_mulVec_unit μ η hηR]
    rw [hs₁, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
      RegularFibre.leftMulMat_mulVec, leftMul_superComp Mv R Lf μ U V hee heo hoe hoo hshape eqv s hmulA,
      ← R.superComp_unit Mv Lf U V eqv s hs η hη he hue b, R.dot_superComp Mv Lf hu hw eqv s,
      hw₂, R.dot_superComp Mv Lf hu hw eqv s, FinSuperStarAlgebra.inner_mul_left, FinSuperStarAlgebra.mul_one']
  have hr₁ : (R.fermionFibre Mv).liftPair (fun a c => R.fibreMor P p a c) b b *ᵥ (w₁ - w₂) = w₁ - w₂ := by
    rw [Matrix.mulVec_sub, hstar, hw₂, R.superComp_fix Mv Lf U V eqv s p hU hV]
  obtain ⟨z, hz⟩ := R.exists_superComp_range Mv Lf U V eqv s hs p htot b (w₁ - w₂) hr₁
  have h0 : star (w₁ - w₂) ⬝ᵥ (w₁ - w₂) = 0 := by
    rw [star_sub, sub_dotProduct, hz, hdot z, sub_self]
  exact sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp h0)

end GeneratedReading

end SymPlGH.Evaluation.Symmetric
