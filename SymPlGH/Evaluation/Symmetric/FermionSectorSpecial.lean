module

public import SymPlGH.Evaluation.Symmetric.ReadingUnitIdeal

/-!
# The special law of a graded product, carried along a dagger tensor functor

See Lemma 17.16: the restricted products `m_(g,h) = sqrt(r) mu_(g,h)` are
coisometries. For a projection `Pr` and a product `X`, the special law `c ((Pr ⊗ Pr) X)^* (Pr ⊗ Pr) X = Pr` is carried
by a linear dagger tensor functor to its image, with the product read through the tensor structure of the functor
(`map_special_law`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.ComplexDagger
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u v u' v'

variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  {Q : Type u'} [Category.{v'} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  {dP : MonoidalDagger P} {d : MonoidalDagger Q} (Φ : P ⥤ Q) [Φ.Monoidal] [Φ.Linear ℂ]
  (hΦ : DaggerTensorFunctor dP d Φ)

include hΦ in
/-- **A dagger tensor functor carries the special law of a graded product**: from
`c ((Pr ⊗ Pr) X)^* (Pr ⊗ Pr) X = Pr` to the same law for the image of `Pr` and the product `μ ≫ Φ X`. -/
theorem map_special_law {W : P} (Pr : W ⟶ W) (X : W ⊗ W ⟶ W) (c : ℂ)
    (h : c • (dP.adjoint ((Pr ⊗ₘ Pr) ≫ X) ≫ ((Pr ⊗ₘ Pr) ≫ X)) = Pr) :
    c • (d.adjoint ((Φ.map Pr ⊗ₘ Φ.map Pr) ≫ (μ Φ W W ≫ Φ.map X)) ≫
      ((Φ.map Pr ⊗ₘ Φ.map Pr) ≫ (μ Φ W W ≫ Φ.map X))) = Φ.map Pr := by
  have hnat : (Φ.map Pr ⊗ₘ Φ.map Pr) ≫ (μ Φ W W ≫ Φ.map X) = μ Φ W W ≫ Φ.map ((Pr ⊗ₘ Pr) ≫ X) := by
    rw [← Category.assoc, Functor.LaxMonoidal.μ_natural, Category.assoc, Φ.map_comp]
  have hμ : d.adjoint (μ Φ W W) ≫ μ Φ W W = 𝟙 _ := by
    have hu := hΦ.μ_unitary W W
    simp only [Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv] at hu
    rw [hu, Functor.Monoidal.δ_μ]
  rw [hnat, d.adjoint_comp, ← hΦ.map_adjoint, Category.assoc, ← Category.assoc (d.adjoint (μ Φ W W)), hμ,
    Category.id_comp, ← Φ.map_comp, ← Φ.map_smul, h]

include hΦ in
/-- `map_special_law` with the image of the projection given by an equation. -/
theorem map_special_law_of_eq {W : P} (Pr : W ⟶ W) (X : W ⊗ W ⟶ W) (c : ℂ) {Pc : Φ.obj W ⟶ Φ.obj W}
    (hPc : Φ.map Pr = Pc) (h : c • (dP.adjoint ((Pr ⊗ₘ Pr) ≫ X) ≫ ((Pr ⊗ₘ Pr) ≫ X)) = Pr) :
    c • (d.adjoint ((Pc ⊗ₘ Pc) ≫ (μ Φ W W ≫ Φ.map X)) ≫ ((Pc ⊗ₘ Pc) ≫ (μ Φ W W ≫ Φ.map X))) = Pc := by
  subst hPc
  exact map_special_law Φ hΦ Pr X c h

/-- The square root of a natural number times its conjugate. -/
theorem sqrt_natCast_mul_star (n : ℕ) :
    (((Real.sqrt (n : ℝ)) : ℂ)) * star (((Real.sqrt (n : ℝ)) : ℂ)) = (n : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_natCast]

end SymPlGH.Evaluation.Symmetric
