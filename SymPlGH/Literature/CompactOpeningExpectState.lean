module

public import SymPlGH.Literature.CompactOpeningDaggerStructure
public import SymPlGH.Literature.CompactOpeningRegularRepresentation

/-!
# Faithful regular states from the trivial coefficient

The normalized square read makes the composite of expectation and
a source state positive, real on squares and faithful. Realness
on squares gives Hermitian symmetry by polarization with the unit.
-/

@[expose] public section

namespace SymPlGH.ComplexDagger

open CategoryTheory

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
variable {d : ComplexDagger C} {X Y : C}

/-- The state of `f ≫ f†` is real. -/
theorem RowState.square_im_eq_zero (h : RowState d X) (f : X ⟶ Y) :
    (h.functional (f ≫ d.adjoint f)).im = 0 := by
  have hself := h.hermitian (f ≫ d.adjoint f)
  rw [d.adjoint_comp, d.adjoint_adjoint] at hself
  have hi := congrArg Complex.im hself
  rw [Complex.star_def, Complex.conj_im] at hi
  linarith

/-- A faithful row state is strictly positive on the square `f f*` of a nonzero arrow. -/
theorem RowState.square_re_pos (h : RowState d X) (f : X ⟶ Y) (hf : f ≠ 0) :
    0 < (h.functional (f ≫ d.adjoint f)).re := by
  refine lt_of_le_of_ne (h.positive Y f) fun hz => hf (h.faithful Y f ?_)
  exact Complex.ext hz.symm (h.square_im_eq_zero f)

/-- A functional that is real on squares is Hermitian. -/
theorem functional_hermitian_of_real_squares (τ : (X ⟶ X) →ₗ[ℂ] ℂ)
    (real : ∀ f : X ⟶ X, (τ (f ≫ d.adjoint f)).im = 0) (f : X ⟶ X) :
    τ (d.adjoint f) = star (τ f) := by
  have one := real (𝟙 X)
  rw [d.adjoint_id, Category.id_comp] at one
  have add := real (f + 𝟙 X)
  simp only [map_add, d.adjoint_id, Preadditive.add_comp, Preadditive.comp_add, Category.id_comp,
    Category.comp_id, Complex.add_im, real, one, zero_add, add_zero] at add
  have i := real (f + Complex.I • 𝟙 X)
  have starI : (starRingEnd ℂ) Complex.I = -Complex.I := Complex.conj_I
  have expansion :
      (f + Complex.I • 𝟙 X) ≫ d.adjoint (f + Complex.I • 𝟙 X) =
        (f ≫ d.adjoint f) + (-Complex.I) • f + Complex.I • d.adjoint f + 𝟙 X := by
    rw [map_add, map_smulₛₗ, starI, d.adjoint_id]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.comp_smul, Linear.smul_comp,
      Category.id_comp, Category.comp_id, smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    abel
  rw [expansion] at i
  simp only [map_add, map_smul, smul_eq_mul, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, neg_zero, zero_mul, add_zero, one_mul, zero_add, neg_one_mul, real, one] at i
  apply Complex.ext
  · rw [Complex.star_def, Complex.conj_re]
    linarith
  · rw [Complex.star_def, Complex.conj_im]
    linarith

end SymPlGH.ComplexDagger

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory ComplexDagger
open scoped Classical

universe uS vS uC vC uJ

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S] [Preadditive S] [Linear ℂ S]
  [MonoidalPreadditive S] [MonoidalLinear ℂ S] [RightRigidCategory S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {I : S ⥤ C} [I.Monoidal] [I.Additive] [I.Linear ℂ]
  {F : S ⥤ ModuleCat.{0} ℂ} [F.Monoidal] [F.Additive] [F.Linear ℂ]
variable {dS : MonoidalDagger S} {d : MonoidalDagger C} {X : C}
  {J : Type uJ} {γ : J → S} {i : J}
variable (K : DaggerFibre dS d I F) (B : NormalizedDualBasis F γ) (D : SectorDecomposition γ)
  (hUnit : γ i ≅ 𝟙_ S)
  (e : ∀ k, B.dual k ≅ (γ k)ᘁ)
  (cup : ∀ k, d.adjoint (transportedCup (I := I) (B.pairing k).coevaluation) =
    (I.map (e k).hom ▷ I.obj (γ k)) ≫ transportedCap (ε_ (γ k) ((γ k)ᘁ)))
  (vector : ∀ k (p : Fin (B.dim k)), F.map (e k).hom (B.dualVector k p) =
    K.vectors.conjugate (γ k) (B.basis k p))
  (τ : d.toComplexDagger.RowState X)

include cup vector in
theorem expect_adjoint_square_real {Y : C} (f : Hom I F X Y) :
    (τ.functional (expect D hUnit (comp f (K.daggerOpened.adjoint f)))).im = 0 := by
  change (τ.functional (expect D hUnit (comp f (openedAdjoint d K.vectors K.preserves f)))).im = 0
  rw [← basisAdjoint_eq_openedAdjoint d K.vectors K.preserves B D e cup vector]
  rw [expect_basisAdjoint_eq_sum]
  simp only [map_sum, Complex.im_sum, map_smul, smul_eq_mul]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_im, τ.square_im_eq_zero]
  simp

/-- The trivial coefficient and a faithful source state supply a
faithful row for all outgoing arrows of the algebraic opening. -/
noncomputable def expectRowState
    (bendInjective : ∀ (Y : C) k, Function.Injective
      (bentCoefficient (I := I) (X := X) (Y := Y) (B.pairing k).coevaluation)) :
    K.daggerOpened.RowState (show Opened I F from X) where
  functional := τ.functional ∘ₗ expect D hUnit
  hermitian :=
    functional_hermitian_of_real_squares _ (expect_adjoint_square_real K B D hUnit e cup vector τ)
  positive Y f := by
    by_cases zero : f = 0
    · rw [zero]
      change 0 ≤ (τ.functional (expect D hUnit (comp (0 : Hom I F X (show C from Y))
        (openedAdjoint d K.vectors K.preserves 0)))).re
      simp
    · change 0 ≤ (τ.functional (expect D hUnit (comp f (openedAdjoint d K.vectors K.preserves f)))).re
      exact (expect_openedAdjoint_pos d K.vectors K.preserves B D hUnit e cup vector
        τ.functional τ.positive (fun _ => τ.square_re_pos) (bendInjective Y) f zero).le
  faithful Y f hf := by
    by_contra! nz
    have hp := expect_openedAdjoint_pos d K.vectors K.preserves B D hUnit e cup vector
      τ.functional τ.positive (fun _ => τ.square_re_pos) (bendInjective Y) f nz
    exact hp.ne' (congrArg Complex.re hf)

end SymPlGH.CompactOpening
