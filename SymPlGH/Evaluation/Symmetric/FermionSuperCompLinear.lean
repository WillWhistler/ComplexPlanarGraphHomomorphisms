module

public import SymPlGH.Evaluation.Symmetric.FermionQueerStar

/-!
# The component map of coordinate vectors is linear, graded and injective

See Lemma 17.16.

The component of a coordinate vector at a label is linear in the vector (`superCompLin`), carries the parity of the
coordinate algebra to the grading of the fibre (`superComp_gradingOp`), and for orthonormal points and `s ≠ 0` it is
injective, its inner products being `|s|²` times those of the coordinates (`superComp_eq_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Spaces OrderedCoordinateMatrix
open SymPlGH.Evaluation.Ordinary (flipLabel relTensorVec RegularFermionFibre RegularFibre)
open SymPlGH.Algebra.SuperStar
open SymPlGH.Algebra.Super (sgn gradingOp)

open scoped ComplexOrder

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}

namespace GeneratedReading

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {P : PointedLabels d (J₀ × Bool)} {f : Q} {ε : f ⊗ f ≅ 𝟙_ Q}
  (Mv : FermionMove P f ε) {L : Type} {F : Alphabet L} (R : GeneratedReading d F) (Lf : LeftFermion Mv)
  {N : Word L} {m m' : ℕ} (U : Fin m → (𝟙_ Q ⟶ R.w N)) (V : Fin m' → (f ⟶ R.w N))
  {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) (s : ℂ)

/-- **The component map at a label** as a linear map of the coordinate vectors. -/
def superCompLin (b : J₀) : (Fin A.N → ℂ) →ₗ[ℂ] ((R.fermionFibre Mv).pairFibre.Idx N b b → ℂ) where
  toFun x := R.superComp Mv Lf U V eqv s x b
  map_add' x y := by
    simp only [superComp, Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [superComp, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun a _ => by ring_nf

/-- The linear component map is the super component map. -/
theorem superCompLin_apply (b : J₀) (x : Fin A.N → ℂ) :
    R.superCompLin Mv Lf U V eqv s b x = R.superComp Mv Lf U V eqv s x b := rfl

/-- **The component map carries the parity of the coordinates to the grading of the fibre.** -/
theorem superComp_gradingOp (hγ : ∀ x k, (A.γ *ᵥ x) (eqv k) = sgn (ptPar k) * x (eqv k)) (x : Fin A.N → ℂ)
    (b : J₀) :
    gradingOp ((R.fermionFibre Mv).pairPar N b b) *ᵥ R.superComp Mv Lf U V eqv s x b =
      R.superComp Mv Lf U V eqv s (A.γ *ᵥ x) b := by
  unfold superComp
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mulVec_smul, basisComp_grade, smul_smul, hγ x a]
  ring_nf

/-- **The component map is injective** for orthonormal points and `s ≠ 0`. -/
theorem superComp_eq_zero {U : Fin m → (𝟙_ Q ⟶ R.w N)} {V : Fin m' → (f ⟶ R.w N)}
    (hu : ∀ i i', U i' ≫ d.adjoint (U i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
    (hw : ∀ j j', V j' ≫ d.adjoint (V j) = (if j = j' then (1 : ℂ) else 0) • 𝟙 _) (hs : s ≠ 0)
    (x : Fin A.N → ℂ) (b : J₀) (h0 : R.superComp Mv Lf U V eqv s x b = 0) : x = 0 := by
  have h := R.dot_superComp Mv Lf hu hw eqv s x x b
  rw [h0, star_zero, zero_dotProduct] at h
  have hss : star s * s ≠ 0 := mul_ne_zero (star_ne_zero.mpr hs) hs
  have hi : FinSuperStarAlgebra.inner x x = 0 := (mul_eq_zero.mp h.symm).resolve_left hss
  exact dotProduct_star_self_eq_zero.mp hi

end GeneratedReading

end SymPlGH.Evaluation.Symmetric
