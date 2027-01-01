module

public import SymPlGH.Evaluation.Symmetric.FermionQueerFibre
public import SymPlGH.Evaluation.Ordinary.FibreStarAction
public import SymPlGH.Evaluation.Ordinary.FermionPairNeutralAlg

/-!
# The star of the coordinate superalgebra on the neutral fibre over the pairs

See Lemmas 17.16 and 17.27 (type Q: the odd central involution is self-adjoint).

For orthonormal points the components of coordinate vectors have the inner products of the coordinate algebra up to
`|s|²` (`dot_superComp`). So the adjoint of the left multiplication by the component of `x` is the left multiplication
by the component of its star (`leftMulMat_superComp_conjTranspose`), and for a Frobenius product the star of the fibre
is the star of the coordinate algebra (`fibreStar_superComp`): a self-adjoint central involution of `A` is fixed by
the star of the fibre, the fourth conjunct of `hqueer`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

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

include hu hw in
/-- **The components of coordinate vectors have the inner products of the coordinate algebra** up to `|s|²`. -/
theorem dot_superComp (x y : Fin A.N → ℂ) (b : J₀) :
    star (R.superComp Mv Lf U V eqv s x b) ⬝ᵥ R.superComp Mv Lf U V eqv s y b =
      (star s * s) * FinSuperStarAlgebra.inner x y := by
  unfold superComp
  simp only [star_sum, star_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  have ho : ∀ a a', star (R.basisComp Mv Lf U V a b) ⬝ᵥ R.basisComp Mv Lf U V a' b = if a = a' then 1 else 0 :=
    R.comp_orthonormal Mv Lf hu hw b
  simp only [ho, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [FinSuperStarAlgebra.inner_def, dotProduct, ← Equiv.sum_comp eqv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Pi.star_apply, star_mul']
  ring

variable (μ : F.homSpan (.tensor N N) N) {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ}
  (hee : ∀ i j, (λ_ (𝟙_ Q)).inv ≫ (U i ⊗ₘ U j) ≫ R.pointMul μ = ∑ k, M (.inl i) (.inl j) (.inl k) • U k)
  (heo : ∀ i j, (λ_ f).inv ≫ (U i ⊗ₘ V j) ≫ R.pointMul μ = ∑ k, M (.inl i) (.inr j) (.inr k) • V k)
  (hoe : ∀ i j, (ρ_ f).inv ≫ (V i ⊗ₘ U j) ≫ R.pointMul μ = ∑ k, M (.inr i) (.inl j) (.inr k) • V k)
  (hoo : ∀ i j, ε.inv ≫ (V i ⊗ₘ V j) ≫ R.pointMul μ = ∑ k, M (.inr i) (.inr j) (.inl k) • U k)
  (hshape : ∀ a b k, M a b k ≠ 0 → ptPar a + ptPar b = ptPar k)
  (hmulA : ∀ x y k, A.mul x y (eqv k) = ∑ a, ∑ b, s * M a b k * x (eqv a) * y (eqv b))
  (htot : ∀ (b : J₀) (t : Bool) (h : P.obj (b, false) ⟶ R.w N ⊗ P.obj (b, t)),
    h ≫ ((∑ i, d.adjoint (U i) ≫ U i + ∑ j, d.adjoint (V j) ≫ V j) ▷ P.obj (b, t)) = h)

include hu hw hee heo hoe hoo hshape hmulA htot in
/-- **The adjoint of the left multiplication by a component is the left multiplication by the component of the
star.** -/
theorem leftMulMat_superComp_conjTranspose (hs : s ≠ 0) (x : Fin A.N → ℂ) (b : J₀) :
    ((R.fermionFibre Mv).pairFibre.leftMulMat μ (R.superComp Mv Lf U V eqv s x b) b)ᴴ =
      (R.fermionFibre Mv).pairFibre.leftMulMat μ (R.superComp Mv Lf U V eqv s (A.sstar x) b) b := by
  set L₁ := ((R.fermionFibre Mv).pairFibre.leftMulMat μ (R.superComp Mv Lf U V eqv s x b) b)ᴴ
  set L₂ := (R.fermionFibre Mv).pairFibre.leftMulMat μ (R.superComp Mv Lf U V eqv s (A.sstar x) b) b
  have hdot : ∀ w v, star w ⬝ᵥ (L₁ *ᵥ v) = star w ⬝ᵥ (L₂ *ᵥ v) := fun w v => by
    obtain ⟨z, rfl⟩ := R.exists_superComp Mv Lf U V eqv s hs htot b w
    obtain ⟨y, rfl⟩ := R.exists_superComp Mv Lf U V eqv s hs htot b v
    have e1 : star (R.superComp Mv Lf U V eqv s z b) ⬝ᵥ (L₁ *ᵥ R.superComp Mv Lf U V eqv s y b) =
        star ((R.fermionFibre Mv).pairFibre.leftMulMat μ (R.superComp Mv Lf U V eqv s x b) b *ᵥ
          R.superComp Mv Lf U V eqv s z b) ⬝ᵥ R.superComp Mv Lf U V eqv s y b := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
    rw [e1, RegularFibre.leftMulMat_mulVec, RegularFibre.leftMulMat_mulVec,
      leftMul_superComp Mv R Lf μ U V hee heo hoe hoo hshape eqv s hmulA,
      leftMul_superComp Mv R Lf μ U V hee heo hoe hoo hshape eqv s hmulA,
      R.dot_superComp Mv Lf hu hw eqv s, R.dot_superComp Mv Lf hu hw eqv s,
      FinSuperStarAlgebra.inner_mul_left, FinSuperStarAlgebra.sstar_sstar]
  refine Matrix.ext_of_mulVec_single fun j => ?_
  have h0 := hdot (L₁ *ᵥ Pi.single j 1 - L₂ *ᵥ Pi.single j 1) (Pi.single j 1)
  rw [← sub_eq_zero, ← dotProduct_sub] at h0
  exact sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp h0)

include hu hw hee heo hoe hoo hshape hmulA htot in
/-- **The star of the fibre is the star of the coordinate algebra** (Lemma 17.16), for a Frobenius product with
unit `η`. -/
theorem fibreStar_superComp (hs : s ≠ 0) (η : F.homSpan .empty N)
    (hηL : μ.1 * (η.1 ⊗ₖ (1 : Mat F.dim N N)) = ofEquiv (Equiv.uniqueProd (Index F.dim N) Unit))
    (hηR : μ.1 * ((1 : Mat F.dim N N) ⊗ₖ η.1) = ofEquiv (Equiv.prodUnique (Index F.dim N) Unit))
    (hF : μ.1ᴴ * μ.1 = ((1 : Mat F.dim N N) ⊗ₖ μ.1) *
      (ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim N)) * (μ.1ᴴ ⊗ₖ (1 : Mat F.dim N N))))
    (x : Fin A.N → ℂ) (b : J₀) :
    (R.fermionFibre Mv).pairFibre.fibreStar μ η (R.superComp Mv Lf U V eqv s x b) =
      R.superComp Mv Lf U V eqv s (A.sstar x) b := by
  have h := ((R.fermionFibre Mv).pairFibre.leftMulMat_conjTranspose_star μ η μ hηL hF
    (R.superComp Mv Lf U V eqv s x b) b).symm.trans
    (R.leftMulMat_superComp_conjTranspose Mv Lf hu hw eqv s μ hee heo hoe hoo hshape hmulA htot hs x b)
  have h2 := congrArg (fun T => T *ᵥ (R.fermionFibre Mv).pairFibre.unitVec η b) h
  simp only [(R.fermionFibre Mv).pairFibre.leftMulMat_mulVec_unit μ η hηR] at h2
  exact h2

end GeneratedReading

end SymPlGH.Evaluation.Symmetric
